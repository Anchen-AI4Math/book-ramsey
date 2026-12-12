module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G00
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data526439 : Trees := [
  ((526439,49709), CertTree.step (.killDeg 11 9 58 false) .leaf),
  ((526439,49927), CertTree.step (.killDeg 11 9 58 false) .leaf),
  ((526439,49931), CertTree.step (.killDeg 11 9 58 false) .leaf),
  ((526439,53291), CertTree.step (.killDeg 11 9 58 false) .leaf),
  ((526439,82477), CertTree.step (.killDeg 11 9 58 false) .leaf),
  ((526439,82695), CertTree.step (.killDeg 11 9 58 false) .leaf),
  ((526439,82699), CertTree.step (.killDeg 11 9 58 false) .leaf),
  ((526439,86059), CertTree.step (.killDeg 11 9 58 false) .leaf),
  ((526439,148011), CertTree.step (.killDeg 11 9 58 false) .leaf),
  ((526439,197163), CertTree.step (.killDeg 11 9 58 false) .leaf),
  ((526439,279055), CertTree.step (.killDeg 11 9 58 false) .leaf),
  ((526439,328207), CertTree.step (.killDeg 11 9 58 false) .leaf)]
theorem done526439 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data526439.map Prod.fst) :=
  solved_of_valid (trees := data526439) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G00
