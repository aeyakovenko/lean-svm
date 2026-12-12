# Strict scalar translation validation (research draft)

The checker compares the extracted Mono program and raw production IR with a
reference fragment, using structural equality rather than hash equality. Its
soundness theorem is conditional only on successful checking. The opt-in
checkedLower wrapper invokes both extractMono and lowerEntrypoint for the same
environment and entrypoint. A separate CI fixture checks a real Lean declaration.

Coverage is deliberately narrow: exact syntax, entry name entry, literal and
UInt64 addition, fixed register allocation and metadata. Other shapes fail closed.
A CI failure of the production fixture means no production acceptance is established.
The main --certify driver is unchanged; source extraction-to-Lean semantics and
full production lowering validation remain open. No TCB reduction is claimed.
