// `Handler.createEntry` on the runtime: a guest signs a book, and the entry is a new account at the address of the two
// (`LeanSVM.Svm.CheckerCreateFixtures`, lean-svm#140).
use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, error::InstructionError, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    solana_transaction_error::TransactionError,
    std::{path::PathBuf, process::Command, sync::OnceLock},
};

const PROGRAM: Address = Address::new_from_array([7; 32]);
const BOOK: Address = Address::new_from_array([11; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);

/// The rent for `size` bytes that the runtime of this test asks for.
fn minimum(size: usize) -> u64 {
    LiteSVM::new().minimum_balance_for_rent_exemption(size)
}

fn elf() -> &'static [u8] {
    static ELF: OnceLock<Vec<u8>> = OnceLock::new();
    ELF.get_or_init(|| {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
        let out = std::env::temp_dir().join(format!("create_account_{}.so", std::process::id()));
        let module = "LeanSVM.Svm.CheckerCreateFixtures.Program";
        let status = Command::new(root.join(".lake/build/bin/lean-svm"))
            .args(["build", module, &format!("{module}.entry"), "-o"])
            .arg(&out)
            .arg("--certify")
            .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
            .current_dir(&root)
            .status()
            .expect("invoke compiler");
        assert!(status.success(), "the program must certify");
        let elf = std::fs::read(&out).unwrap();
        std::fs::remove_file(&out).unwrap();
        elf
    })
}

fn system_account(lamports: u64) -> Account {
    Account { lamports, data: vec![], owner: SYSTEM, executable: false, rent_epoch: 0 }
}

struct World {
    svm: LiteSVM,
    fees: Keypair,
    guest: Keypair,
    entry: Address,
    bump: u8,
}

impl World {
    /// A book with 4 guests, and a guest with `lamports`. Somebody else pays the fees.
    fn new(lamports: u64) -> Self {
        let mut svm = LiteSVM::new();
        svm.add_program(PROGRAM, elf()).unwrap();
        let (fees, guest) = (Keypair::new(), Keypair::new());
        svm.airdrop(&fees.pubkey(), 10_000_000_000).unwrap();
        svm.set_account(guest.pubkey(), system_account(lamports)).unwrap();
        let mut data = b"BOOK\0\0\0\0".to_vec();
        data.extend(4u64.to_le_bytes());
        svm.set_account(BOOK, Account { lamports: 10_000_000, data, owner: PROGRAM, executable: false, rent_epoch: 0 })
            .unwrap();
        let (entry, bump) =
            Address::find_program_address(&[b"uest", BOOK.as_ref(), guest.pubkey().as_ref()], &PROGRAM);
        svm.warp_to_slot(100);
        World { svm, fees, guest, entry, bump }
    }

    /// The guest signs, with the new account at `entry`.
    fn sign(&mut self, entry: Address) -> Result<(), TransactionError> {
        self.svm.expire_blockhash();
        let accounts = vec![
            AccountMeta::new(BOOK, false),
            AccountMeta::new(entry, false),
            AccountMeta::new(self.guest.pubkey(), true),
            AccountMeta::new_readonly(SYSTEM, false),
        ];
        let instruction = Instruction { program_id: PROGRAM, accounts, data: vec![0] };
        let message = Message::new(&[instruction], Some(&self.fees.pubkey()));
        let transaction = Transaction::new(&[&self.fees, &self.guest], message, self.svm.latest_blockhash());
        self.svm.send_transaction(transaction).map(|_| ()).map_err(|failed| failed.err)
    }

    fn guests(&self) -> u64 {
        u64::from_le_bytes(self.svm.get_account(&BOOK).unwrap().data[8..16].try_into().unwrap())
    }

    fn lamports(&self, address: &Address) -> u64 {
        self.svm.get_account(address).map_or(0, |account| account.lamports)
    }

    fn assert_signed(&self, lamports: u64) {
        let entry = self.svm.get_account(&self.entry).unwrap();
        let mut data = b"GUST".to_vec();
        data.extend([self.bump, 0, 0, 0]);
        data.extend(5u64.to_le_bytes());
        data.extend(100u64.to_le_bytes());
        assert_eq!((entry.owner, entry.lamports, entry.data, entry.executable), (PROGRAM, lamports, data, false));
        assert_eq!(self.guests(), 5);
    }

    /// The transaction failed: no entry, no new guest, the guest paid nothing.
    fn assert_unchanged(&self, entry: &Address, lamports: u64) {
        assert_eq!(self.lamports(entry), 0);
        assert_eq!(self.guests(), 4);
        assert_eq!(self.lamports(&self.guest.pubkey()), lamports);
    }
}

fn refused(code: InstructionError) -> Result<(), TransactionError> {
    Err(TransactionError::InstructionError(0, code))
}

#[test]
fn a_guest_signs_once() {
    let full = minimum(24);
    let mut world = World::new(10_000_000);
    assert_eq!(world.sign(world.entry), Ok(()));
    world.assert_signed(full);
    assert_eq!(world.lamports(&world.guest.pubkey()), 10_000_000 - full);
    // The entry is there now, so a second one is refused.
    assert_eq!(world.sign(world.entry), refused(InstructionError::AccountAlreadyInitialized));
    world.assert_signed(full);
}

/// The guest pays only what is missing, and nothing if nothing is.
#[test]
fn lamports_sent_first_do_not_block_it() {
    let (full, empty) = (minimum(24), minimum(0));
    for sent in [empty, full, full + 1] {
        let mut world = World::new(10_000_000);
        world.svm.set_account(world.entry, system_account(sent)).unwrap();
        assert_eq!(world.sign(world.entry), Ok(()));
        world.assert_signed(sent.max(full));
        let paid = full.saturating_sub(sent);
        assert_eq!(world.lamports(&world.guest.pubkey()), 10_000_000 - paid);
    }
}

#[test]
fn another_address_is_refused() {
    let mut world = World::new(10_000_000);
    let guest = world.guest.pubkey();
    // The address of the same seeds with another bump, and one that is no address of the program.
    let seeds: [&[u8]; 3] = [b"uest", BOOK.as_ref(), guest.as_ref()];
    let best = Address::find_program_address(&seeds, &PROGRAM).1;
    let lower = (0..best).rev().find_map(|bump| {
        Address::create_program_address(&[seeds[0], seeds[1], seeds[2], &[bump]], &PROGRAM).ok()
    });
    for other in [lower.unwrap(), Address::new_from_array([12; 32])] {
        assert_eq!(world.sign(other), refused(InstructionError::InvalidSeeds));
        world.assert_unchanged(&other, 10_000_000);
    }
}

/// The runtime lets an account end with nothing or with its rent, but not between.
#[test]
fn a_payer_cannot_be_left_below_the_minimum() {
    let (full, empty) = (minimum(24), minimum(0));
    let mut world = World::new(full + empty - 1);
    let failed = world.sign(world.entry).unwrap_err();
    assert!(matches!(failed, TransactionError::InsufficientFundsForRent { .. }), "{failed:?}");
    world.assert_unchanged(&world.entry, full + empty - 1);
    for left in [0, empty] {
        let mut world = World::new(full + left);
        assert_eq!(world.sign(world.entry), Ok(()));
        world.assert_signed(full);
        assert_eq!(world.lamports(&world.guest.pubkey()), left);
    }
}

#[test]
fn a_payer_without_enough_is_refused() {
    let full = minimum(24);
    let mut world = World::new(full - 1);
    assert!(matches!(world.sign(world.entry), Err(TransactionError::InstructionError(0, _))));
    world.assert_unchanged(&world.entry, full - 1);
}
