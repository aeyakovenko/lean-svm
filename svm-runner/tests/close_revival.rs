// lean-svm#199: a closed record cannot come back within its transaction (`LeanSVM.Verify.CloseLifeTest.entry`).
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
    std::{path::PathBuf, process::Command},
};

const SYSTEM: Address = Address::new_from_array([0; 32]);
const TAG: u64 = 77;

fn compile() -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join("close_revival.so");
    let status = Command::new(root.join(".lake/build/bin/lean-svm"))
        .args([
            "build",
            "LeanSVM.Verify.CloseLifeTest",
            "LeanSVM.Verify.CloseLifeTest.entry",
            "-o",
        ])
        .args([out.to_str().unwrap(), "--certify"])
        .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
        .current_dir(&root)
        .status()
        .expect("invoke compiler");
    assert!(status.success(), "entry must certify");
    std::fs::read(out).unwrap()
}

#[derive(Clone, Copy)]
enum Step {
    Create,
    Use,
    Close,
    /// Lamports sent to the record's address with a transfer.
    Fund,
}
use Step::*;

struct World {
    svm: LiteSVM,
    program: Address,
    payer: Keypair,
    record: Address,
    bump: u8,
    seeds: [Address; 2],
}

impl World {
    fn new(elf: &[u8]) -> Self {
        let mut svm = LiteSVM::new();
        let program = Address::new_from_array([7; 32]);
        svm.add_program(program, elf).unwrap();
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
        let seeds = [
            Address::new_from_array([8; 32]),
            Address::new_from_array([9; 32]),
        ];
        let (record, bump) = Address::find_program_address(
            &[&7u32.to_le_bytes(), seeds[0].as_ref(), seeds[1].as_ref()],
            &program,
        );
        World {
            svm,
            program,
            payer,
            record,
            bump,
            seeds,
        }
    }

    fn step(&self, step: Step) -> Instruction {
        let op = match step {
            Create => 0,
            Use => 1,
            Close => 2,
            Fund => {
                let mut data = vec![2, 0, 0, 0];
                data.extend(5_000_000u64.to_le_bytes());
                let accounts = vec![
                    AccountMeta::new(self.payer.pubkey(), true),
                    AccountMeta::new(self.record, false),
                ];
                return Instruction {
                    program_id: SYSTEM,
                    data,
                    accounts,
                };
            }
        };
        let accounts = vec![
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new(self.payer.pubkey(), true),
            AccountMeta::new(self.record, false),
            AccountMeta::new_readonly(self.seeds[0], false),
            AccountMeta::new_readonly(self.seeds[1], false),
        ];
        Instruction {
            program_id: self.program,
            data: vec![self.bump, op],
            accounts,
        }
    }

    /// All steps in one transaction.
    fn transaction(&mut self, steps: &[Step]) -> Result<(), TransactionError> {
        let instructions: Vec<_> = steps.iter().map(|step| self.step(*step)).collect();
        let message = Message::new(&instructions, Some(&self.payer.pubkey()));
        let tx = Transaction::new(&[&self.payer], message, self.svm.latest_blockhash());
        let result = self.svm.send_transaction(tx).map(|_| ()).map_err(|e| e.err);
        self.svm.expire_blockhash();
        result
    }

    /// The account at the record's address, `None` if there is none.
    fn record(&self) -> Option<Account> {
        self.svm
            .get_account(&self.record)
            .filter(|account| account.lamports != 0)
    }

    /// The record is there with its tag and the given count, and everything else in it is 0.
    fn assert_record(&self, count: u64) {
        let account = self.record().expect("the record is there");
        assert_eq!(account.owner, self.program);
        let mut data = vec![0u8; 64];
        data[..8].copy_from_slice(&TAG.to_le_bytes());
        data[56..].copy_from_slice(&count.to_le_bytes());
        assert_eq!(account.data, data);
    }
}

fn refused(index: u8, error: InstructionError) -> Result<(), TransactionError> {
    Err(TransactionError::InstructionError(index, error))
}

#[test]
fn a_closed_record_does_not_come_back() {
    let elf = compile();
    // A used record, so that data left behind would be seen.
    let used = || {
        let mut world = World::new(&elf);
        assert_eq!(world.transaction(&[Create, Use, Use]), Ok(()));
        world.assert_record(2);
        world
    };

    // The close itself: the payer has all lamports of the record, minus the fee.
    let mut world = used();
    let lamports = |world: &World, key| world.svm.get_account(&key).unwrap().lamports;
    let payer = world.payer.pubkey();
    let both = lamports(&world, payer) + lamports(&world, world.record);
    assert_eq!(world.transaction(&[Close]), Ok(()));
    assert_eq!(world.record(), None);
    assert_eq!(lamports(&world, payer), both - 5000);

    // The bug: close, send lamports, use the old record again.
    let mut world = used();
    assert_eq!(
        world.transaction(&[Close, Fund, Use]),
        refused(2, InstructionError::IllegalOwner)
    );
    world.assert_record(2);

    // Without the use the address ends as a plain account with the lamports that were sent.
    let mut world = used();
    assert_eq!(world.transaction(&[Close, Fund]), Ok(()));
    let account = world.record().unwrap();
    assert_eq!(
        (account.owner, account.lamports, account.data.len()),
        (SYSTEM, 5_000_000, 0)
    );

    // Creating it again starts from zero data, in the same and in the next transaction, with and without lamports.
    for steps in [
        &[&[Close, Create][..]][..],
        &[&[Close, Fund, Create]],
        &[&[Close], &[Create]],
        &[&[Close, Fund], &[Create]],
    ] {
        let mut world = used();
        for transaction in steps {
            assert_eq!(world.transaction(transaction), Ok(()));
        }
        world.assert_record(0);
    }

    // A second close.
    for steps in [&[Close, Close][..], &[Close, Fund, Close]] {
        let mut world = used();
        let last = steps.len() as u8 - 1;
        assert_eq!(
            world.transaction(steps),
            refused(last, InstructionError::IllegalOwner)
        );
        world.assert_record(2);
    }
}
