# `native-trust` LRAT addon, vendored

`LeapsInBounds/Proofs/Book310/NativeTrust/` carries three files from

* https://github.com/tejasvi/native-trust
* commit `903d989f4b1057ab97c7ed5b7cd7bd78e4c3bc28` (NativeTrust 1.1.0, 2026-10-30)

| file here | upstream path |
|---|---|
| `LratBits.lean` | `addons/lrat/LratBits.lean` |
| `LratBitsSound.lean` | `addons/lrat/LratBitsSound.lean` |
| `LratAdapter.lean` | `addons/lrat/adapter-4.31/LratAdapter.lean` |

Copyright the `native-trust` authors. Licensed under the Apache License, Version 2.0; the
license text is in `LICENSE` in this directory, as Apache-2.0 §4(a) requires.

## Why these three files

`LratBits` is a CNF/RUP checker whose clauses and partial assignments are pairs of `Nat`
bitmasks: bit `v` of the first component is the literal `v`, bit `v` of the second the literal
`¬v`. Unit propagation is then `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft` and
`Nat.beq`, which the kernel evaluates with GMP, and the clause store is a binary trie over
clause ids, forced at every insertion. The certificate's hints carry the variable each hint
makes unit — computed by compiled code, rechecked by the kernel.

`LratBitsSound` proves that `checkBits F acts = true` implies no assignment satisfies every
clause of `F`, using only core lemmas. `LratAdapter` is the 12-line bridge from that statement
to core's `Std.Sat.CNF.Unsat`; the `adapter-4.31` flavour is the one that matches Lean 4.31 to
4.34, and the original project used 4.33.1. The current port uses 4.36.0.

The rest of `native-trust` — the bit-blaster (`BitsKernel.lean`, `BvdKC.lean`) and
`AxCheck.lean` — is **not** vendored. Only the LRAT checker is used.

## Exact local changes

The new location lets the platform checker replay these declarations. The upstream files were
non-`module` files and are imported from `module` files here, which Lean forbids, so:

1. a `module` line is added at the top of each file;
2. `import X` becomes `public import <in-project path>` (upstream's `LratBits`,
   `LratBitsSound` and `Std.Sat.CNF`), because the exported statements mention `BAct` and
   `CNF`;
3. an `@[expose] public section` line is added, so that the definitions are visible to the
   importing modules.

The proofs of `LratBitsSound` are unchanged. For Lean 4.36 we also modified
`LratAdapter.lean` to read the literal lists of packed clauses. Its soundness
proof uses the project lemma `Rup.clause_eval_eq`, proved by clause induction.
The conclusion still refers to `Std.Sat.CNF.Unsat`.

## Rejected alternative

The checker is also *reimplemented* in this development, from scratch, as
`LeapsInBounds/Proofs/RupSteps.lean`: a list-based checker whose soundness theorem
`Rup.Resolve.unsat_of_check` is proved here and whose negative tests are in
`RupStepsNegative.lean`. It is kept as the reference implementation and it accepts the same
certificates, but on the same input it needs more than 20 minutes and more than 24 GiB where
this checker needs about 130 seconds and 4 GiB — see `exact/lean-replay/README.md`.
