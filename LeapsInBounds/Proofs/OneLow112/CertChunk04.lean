module

public import LeapsInBounds.Proofs.OneLow112.Hints

@[expose] public section

namespace LeapsInBounds.Proofs.OneLow112

open LeapsInBounds.Proofs.BookRamseyOneLow112
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
def certTree04 : BTree (List ℕ × Cert112) :=
  withHints Packed.block04 "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"

theorem certTree04_ok : certTree04.all certCheckFn = true := by decide +kernel

#print axioms certTree04_ok
end LeapsInBounds.Proofs.OneLow112
