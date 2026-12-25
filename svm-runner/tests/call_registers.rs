//! lean-svm#173: two facts about calls inside a program, in the VM that LiteSVM runs (solana-sbpf).
//! A caller reads the callee's r1 after `exit`, and a callee reads its caller's r6 and r7 at entry.
//! `call` keeps every register; `exit` puts back r6..r9 and the frame pointer and keeps r0..r5.
//!
//! The compiler writes sBPF v3 (`e_flags = 3`, `LeanSVM/SBPF/ELF.lean`), the version run here.
//!
//! In solana-sbpf 0.23.0: `interpreter.rs:138-145` (`push_frame` copies r6..r9 into the frame and
//! changes none), `interpreter.rs:588-603` (`exit` puts back r10 and r6..r9 only),
//! `jit.rs:1565-1600` (the call prologue stores r6..r9 and moves r10), `jit.rs:851-865` (`exit`
//! counts the depth down and returns), `jit.rs:1164-1168` (the caller pops r10 and r6..r9).
//!
//! LiteSVM compiles to native code on x86-64 and interprets elsewhere. These tests run the
//! interpreter everywhere and the compiled code on x86-64. The compiled cases passed on
//! 2026-12-25 in an x86-64 build under qemu-user 6.2, not on x86-64 hardware.

use solana_sbpf::{
    ebpf,
    elf::Executable,
    memory_region::MemoryMapping,
    program::{BuiltinProgram, FunctionRegistry, SBPFVersion},
    vm::{CallFrame, Config, ContextObject, EbpfVm, ExecutionMode},
};
use std::{ptr::NonNull, sync::Arc};

const VERSION: SBPFVersion = SBPFVersion::V3;

struct Meter {
    remaining: u64,
    mapping: MemoryMapping,
}

impl ContextObject for Meter {
    fn consume(&mut self, amount: u64) {
        self.remaining = self.remaining.saturating_sub(amount);
    }
    fn get_remaining(&self) -> u64 {
        self.remaining
    }
    fn active_mapping_ptr(&mut self) -> NonNull<MemoryMapping> {
        NonNull::from(&mut self.mapping)
    }
}

fn insn(opc: u8, dst: u8, src: u8, imm: i32) -> [u8; 8] {
    let [a, b, c, d] = imm.to_le_bytes();
    [opc, src << 4 | dst, 0, 0, a, b, c, d]
}
fn set(dst: u8, imm: i32) -> [u8; 8] {
    insn(ebpf::MOV64_IMM, dst, 0, imm)
}
fn mov(dst: u8, src: u8) -> [u8; 8] {
    insn(ebpf::MOV64_REG, dst, src, 0)
}
/// `dst = dst * 10 + src`: the result spells out what was read, in order.
fn push(dst: u8, src: u8) -> [[u8; 8]; 2] {
    [insn(ebpf::MUL64_IMM, dst, 0, 10), insn(ebpf::ADD64_REG, dst, src, 0)]
}

/// An instruction, or a call of the function with this index.
enum Op {
    I([u8; 8]),
    Call(usize),
}
use Op::{Call, I};

/// Lays the functions out one after another and runs the first. Returns r0.
fn run(functions: &[Vec<Op>], jit: bool) -> u64 {
    let starts: Vec<usize> = functions
        .iter()
        .scan(0, |at, f| {
            let start = *at;
            *at += f.len() + 1;
            Some(start)
        })
        .collect();
    let mut text = Vec::new();
    for f in functions {
        for op in f {
            let pc = text.len() / 8;
            text.extend(match op {
                I(bytes) => *bytes,
                Call(callee) => insn(ebpf::CALL_IMM, 0, 1, starts[*callee] as i32 - pc as i32 - 1),
            });
        }
        text.extend(insn(ebpf::EXIT, 0, 0, 0));
    }

    let loader = Arc::new(BuiltinProgram::new_loader(Config::default()));
    let mapping = unsafe { MemoryMapping::new(vec![], loader.get_config(), VERSION) }.unwrap();
    let executable =
        Executable::<Meter>::new_from_text_bytes(&text, loader.clone(), VERSION, FunctionRegistry::default())
            .unwrap();
    #[cfg(target_arch = "x86_64")]
    if jit {
        executable.jit_compile().unwrap();
    }
    let mut meter = Meter { remaining: 10_000, mapping };
    let mut frames = vec![CallFrame::default(); Config::default().max_call_depth];
    let mut mode = if jit { ExecutionMode::Jit } else { ExecutionMode::Interpreted };
    let mut vm = EbpfVm::new(loader, VERSION, &mut meter, 0);
    let (_, result) = vm.execute_program(&executable, &mut mode, &mut frames);
    let result: Result<u64, _> = result.into();
    result.unwrap()
}

/// The caller reads r0 and r1 of a callee that has returned.
fn result_depth_1() -> (Vec<Vec<Op>>, u64) {
    let main = vec![I(set(1, 1)), Call(1), I(mov(6, 1)), I(push(0, 6)[0]), I(push(0, 6)[1])];
    let f = vec![I(set(0, 5)), I(set(1, 2))];
    (vec![main, f], 52)
}

/// The same three calls deep: every level reads r1 of the one below and returns its own.
fn result_depth_3() -> (Vec<Vec<Op>>, u64) {
    let pass = |callee, digit| {
        let [mul, add] = push(1, 2);
        vec![I(set(1, 0)), Call(callee), I(set(2, digit)), I(mul), I(add)]
    };
    let [mul, add] = push(0, 1);
    let main = vec![I(set(1, 0)), Call(1), I(mul), I(add)];
    let leaf = vec![I(set(0, 7)), I(set(1, 3))];
    (vec![main, pass(2, 1), pass(3, 2), leaf], 391)
}

/// The callee reads r6 and r7 as the caller left them, and the caller has them back afterwards.
fn arguments_depth_1() -> (Vec<Vec<Op>>, u64) {
    let [mul6, add6] = push(0, 6);
    let [mul7, add7] = push(0, 7);
    let main = vec![I(set(6, 1)), I(set(7, 2)), Call(1), I(mul6), I(add6), I(mul7), I(add7)];
    let f = vec![I(mov(0, 6)), I(mul7), I(add7), I(set(6, 9)), I(set(7, 9))];
    (vec![main, f], 1212)
}

/// Three calls deep. r0 collects what each callee reads at entry, then what each level has after
/// its call returns.
fn arguments_depth_3() -> (Vec<Vec<Op>>, u64) {
    let [mul6, add6] = push(0, 6);
    let [mul7, add7] = push(0, 7);
    let read = || [I(mul6), I(add6), I(mul7), I(add7)];
    let level = |callee, a, b| {
        let mut f = Vec::from(read());
        f.extend([I(set(6, a)), I(set(7, b)), Call(callee)]);
        f.extend(read());
        f
    };
    let mut main = vec![I(set(0, 0)), I(set(6, 1)), I(set(7, 2)), Call(1)];
    main.extend(read());
    let mut leaf = Vec::from(read());
    leaf.extend([I(set(6, 9)), I(set(7, 9))]);
    (vec![main, level(2, 3, 4), level(3, 5, 6), leaf], 12_34_56_56_34_12)
}

const CASES: [(&str, fn() -> (Vec<Vec<Op>>, u64)); 4] = [
    ("result, depth 1", result_depth_1),
    ("result, depth 3", result_depth_3),
    ("arguments, depth 1", arguments_depth_1),
    ("arguments, depth 3", arguments_depth_3),
];

fn check(jit: bool) {
    for (name, case) in CASES {
        let (functions, expected) = case();
        assert_eq!(run(&functions, jit), expected, "{name}, jit: {jit}");
    }
}

#[test]
fn interpreter() {
    check(false);
}

#[cfg(target_arch = "x86_64")]
#[test]
fn compiled() {
    check(true);
}
