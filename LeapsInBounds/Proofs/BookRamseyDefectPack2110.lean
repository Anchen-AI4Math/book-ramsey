module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data266779 : Trees := [
  ((266779,21189), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((266779,21196), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((266779,21699), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,53,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,53,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,71,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 2 [(9,9,false,1,6,false)]) <|
  CertTree.step (.pairStep 10 16 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 2 [(9,9,false,0,82,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,57,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 13 512 512 2 [(9,9,false,1,80,false)]) <|
  CertTree.branch 13 14 (CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 17 false) .leaf) (CertTree.branch 9 14 (CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 17 false) .leaf) (CertTree.branch 12 14 (CertTree.branch 0 4 (CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,109,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,47,false)]) <|
  CertTree.step (.killDeg 12 9 20 false) .leaf) (CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,0,109,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,0,47,false)]) <|
  CertTree.step (.killDeg 12 9 20 false) .leaf)) (CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 8 9 60 false) .leaf)))),
  ((266779,21701), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,41,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 4 9 81 false) .leaf),
  ((266779,25283), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((266779,25285), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((266779,25289), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((266779,25292), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((266779,25795), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,2,29,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,57,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 4 9 81 false) .leaf),
  ((266779,25797), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,2,113,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,81,false)]) <|
  CertTree.step (.killDeg 14 9 121 false) .leaf),
  ((266779,28743), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((266779,28749), CertTree.step (.killDeg 3 9 83 false) .leaf),
  ((266779,28757), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((266779,28764), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((266779,28807), CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,53,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 14 9 19 false) .leaf),
  ((266779,28813), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((266779,263877), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 10 9 27 false) .leaf),
  ((266779,271431), CertTree.step (.killDeg 10 9 91 false) .leaf),
  ((266779,271445), CertTree.step (.killDeg 4 9 53 false) .leaf),
  ((266779,271495), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((266779,528583), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 5 9 21 false) .leaf),
  ((266779,528589), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((266779,532679), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 5 9 21 false) .leaf),
  ((266779,532683), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((266779,532685), CertTree.step (.killDeg 3 9 99 false) .leaf)]
theorem done266779 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data266779.map Prod.fst) :=
  solved_of_valid (trees := data266779) (by decide +kernel)

def data263751 : Trees := [
  ((263751,21193), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((263751,22723), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((263751,28747), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((263751,28755), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((263751,28761), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((263751,28807), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((263751,28811), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((263751,274459), CertTree.step (.killDeg 10 9 43 false) .leaf),
  ((263751,528587), CertTree.step (.killDeg 10 9 43 false) .leaf)]
theorem done263751 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data263751.map Prod.fst) :=
  solved_of_valid (trees := data263751) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
