module

public import LeapsInBounds.Proofs.OneLow112.Hints

@[expose] public section

namespace LeapsInBounds.Proofs.OneLow112

open LeapsInBounds.Proofs.BookRamseyOneLow112
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
def certTree05 : BTree (List ℕ × Cert112) :=
  withHints Packed.block05 "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"

theorem certTree05_ok : certTree05.all certCheckFn = true := by decide +kernel

#print axioms certTree05_ok
end LeapsInBounds.Proofs.OneLow112
