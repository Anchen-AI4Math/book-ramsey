module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G20
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data28807 : Trees := [
  ((28807,22097), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((28807,38467), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((28807,38481), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,37,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,27,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,112,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.branch 12 14 (CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 12 9 51 false) .leaf) (CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 12 9 51 false) .leaf)),
  ((28807,45593), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,50,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,0,23,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,84,false)]) <|
  CertTree.branch 0 12 (CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.killDeg 13 9 19 false) .leaf) (CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.killDeg 12 9 19 false) .leaf)),
  ((28807,267795), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 2 [(9,9,false,2,23,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 9 9 83 false) .leaf),
  ((28807,528971), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((28807,528979), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((28807,528981), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((28807,528985), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,90,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.killDeg 4 9 19 false) .leaf),
  ((28807,529491), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,1,27,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,1,27,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,27,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,27,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.killDeg 4 9 18 false) .leaf)]
theorem done28807 : solved ⟨designs[26], ((Equiv.swap 16 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data28807.map Prod.fst) :=
  solved_of_valid (trees := data28807) (by decide +kernel)

def data528583 : Trees := [
  ((528583,22097), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.killDeg 16 9 27 false) .leaf),
  ((528583,26179), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((528583,26193), CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.killDeg 16 9 27 false) .leaf),
  ((528583,29195), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((528583,29203), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((528583,29205), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((528583,29209), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 4 9 51 false) .leaf),
  ((528583,29715), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 6 9 51 false) .leaf),
  ((528583,267795), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,19,false)]) <|
  CertTree.step (.killDeg 2 9 21 false) .leaf),
  ((528583,271891), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 3 17 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 4 6 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 6 9 58 false) .leaf),
  ((528583,533081), CertTree.step (.killDeg 16 9 51 false) .leaf)]
theorem done528583 : solved ⟨designs[26], ((Equiv.swap 16 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data528583.map Prod.fst) :=
  solved_of_valid (trees := data528583) (by decide +kernel)

def data266835 : Trees := [
  ((266835,26209), CertTree.step (.killDeg 17 9 51 false) .leaf),
  ((266835,29221), CertTree.step (.killDeg 17 9 51 false) .leaf),
  ((266835,29731), CertTree.step (.killDeg 17 9 51 false) .leaf),
  ((266835,533093), CertTree.step (.killDeg 17 9 51 false) .leaf),
  ((266835,533603), CertTree.step (.killDeg 17 9 51 false) .leaf),
  ((266835,536615), CertTree.step (.killDeg 17 9 51 false) .leaf)]
theorem done266835 : solved ⟨designs[26], ((Equiv.swap 16 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data266835.map Prod.fst) :=
  solved_of_valid (trees := data266835) (by decide +kernel)

def data266823 : Trees := [
  ((266823,26193), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((266823,29209), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((266823,29715), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((266823,533081), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((266823,533587), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((266823,536603), CertTree.step (.killDeg 2 9 51 false) .leaf)]
theorem done266823 : solved ⟨designs[26], ((Equiv.swap 16 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data266823.map Prod.fst) :=
  solved_of_valid (trees := data266823) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G20
