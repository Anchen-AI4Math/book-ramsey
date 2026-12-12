module
public import LeapsInBounds.Proofs.SevenLow.Compact
@[expose] public section
namespace LeapsInBounds.Proofs.SevenLow.Case004Bits
open Cells LratBits
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def codes : List Nat := [
133734296,
2192492601247,
180248480,
180264937]
theorem accepted : checkBits (cellCNFList 4) (actions 4 codes) = true := by decide +kernel
theorem unsat : (cellCNF 4).Unsat := refute _ codes accepted
end LeapsInBounds.Proofs.SevenLow.Case004Bits
