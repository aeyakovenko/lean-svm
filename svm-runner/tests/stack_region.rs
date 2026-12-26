//! The VM facts `RuntimeInputContract.stackZero` rests on: the whole stack region is zero when an instruction starts,
//! also after an earlier instruction, transaction or caller wrote to it, and it ends at `0x200040000`.
//! The program is `stack_region_elf.lean`.
use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::{path::PathBuf, process::Command};

fn program() -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(format!("stack_region_{}.so", std::process::id()));
    let lake = |args: &[&str]| {
        let status = Command::new("lake").args(args).current_dir(&root).status().expect("run lake");
        assert!(status.success(), "lake {args:?}");
    };
    lake(&["build", "LeanSVM.SBPF.ELF"]);
    lake(&["env", "lean", "--run", "svm-runner/tests/stack_region_elf.lean", out.to_str().unwrap()]);
    std::fs::read(out).unwrap()
}

#[test]
fn the_stack_region_starts_at_zero_and_ends_where_the_model_says() {
    let id = Address::from([7u8; 32]);
    let budget = Address::from_str_const("ComputeBudget111111111111111111111111111111");
    let mut svm = LiteSVM::new();
    svm.add_program(id, &program()).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    // One instruction per mode, after a raised compute limit (so the first is instruction 1).
    let mut run = |modes: &[u8]| {
        let mut limit = vec![2u8];
        limit.extend_from_slice(&1_400_000u32.to_le_bytes());
        let mut ixs = vec![Instruction { program_id: budget, accounts: vec![], data: limit }];
        for &m in modes {
            let accounts = if m == 6 { vec![AccountMeta::new_readonly(id, false)] } else { vec![] };
            ixs.push(Instruction { program_id: id, accounts, data: vec![m, 0, 0, 0, 0, 0, 0, 0] });
        }
        svm.expire_blockhash();
        let msg = Message::new(&ixs, Some(&payer.pubkey()));
        let tx = Transaction::new(&[&payer], msg, svm.latest_blockhash());
        svm.send_transaction(tx).map(|_| ()).map_err(|f| format!("{:?}", f.err))
    };
    // Zero, then filled; zero again in the next instruction and the next transaction, and in a callee by CPI.
    assert_eq!(run(&[0, 0]), Ok(()));
    assert_eq!(run(&[0]), Ok(()));
    assert_eq!(run(&[6]), Ok(()));
    // The deepest frame ends at the top of the region.
    assert_eq!(run(&[1]), Ok(()));
    for (mode, what) in [(2, "depth 64"), (3, "store across the top"), (4, "load below the bottom"), (7, "top")] {
        assert_eq!(run(&[mode]), Err("InstructionError(1, ProgramFailedToComplete)".into()), "{what}");
    }
    // Control: the scan does see a dirty word.
    assert_eq!(run(&[5]), Err("InstructionError(1, Custom(1))".into()));
}
