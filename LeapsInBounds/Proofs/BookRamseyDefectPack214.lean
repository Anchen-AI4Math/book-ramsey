module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data21127 : Trees := [
  ((21127,25417), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,25923), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,28761), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,37705), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,38211), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,41673), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,41795), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,41801), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,42179), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,42307), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,45131), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,45139), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,45145), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,45323), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,264003), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,266841), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,267347), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,270923), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,270931), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,270937), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,271115), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,271431), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,271443), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,271623), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,274459), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,528715), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,532683), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,532807), CertTree.step (.killDeg 7 9 39 false) .leaf),
  ((21127,532811), CertTree.step (.killDeg 7 9 39 false) .leaf)]
theorem done21127 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data21127.map Prod.fst) :=
  solved_of_valid (trees := data21127) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
