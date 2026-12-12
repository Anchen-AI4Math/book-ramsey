module
public import LeapsInBounds.Proofs.SevenLow.Compact
@[expose] public section
namespace LeapsInBounds.Proofs.SevenLow.Case008Bits
open Cells LratBits
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def codes : List Nat := [
133865376,
2194908520359,
180248488,
180264945]
theorem accepted : checkBits (cellCNFList 8) (actions 8 codes) = true := by decide +kernel
theorem unsat : (cellCNF 8).Unsat := refute _ codes accepted
end LeapsInBounds.Proofs.SevenLow.Case008Bits
