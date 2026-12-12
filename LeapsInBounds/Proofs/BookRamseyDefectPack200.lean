module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G20
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data28755 : Trees := [
  ((28755,38497), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((28755,45605), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((28755,267811), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((28755,528997), CertTree.step (.killDeg 14 9 51 false) .leaf)]
theorem done28755 : solved ⟨designs[26], ((Equiv.swap 16 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data28755.map Prod.fst) :=
  solved_of_valid (trees := data28755) (by decide +kernel)

def data28743 : Trees := [
  ((28743,38481), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((28743,45593), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((28743,267795), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((28743,528985), CertTree.step (.killDeg 2 9 51 false) .leaf)]
theorem done28743 : solved ⟨designs[26], ((Equiv.swap 16 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data28743.map Prod.fst) :=
  solved_of_valid (trees := data28743) (by decide +kernel)

def data28757 : Trees := [
  ((28757,22114), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((28757,29226), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((28757,38467), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((28757,38482), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((28757,38497), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,6,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,27,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.branch 1 10 (CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,127,false)]) <|
  CertTree.step (.killDeg 10 9 27 false) .leaf) (CertTree.branch 1 6 (CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,115,false)]) <|
  CertTree.step (.killDeg 0 9 69 false) .leaf) (CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.killDeg 12 9 19 false) .leaf))),
  ((28757,38498), CertTree.step (.pairStep 0 5 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,2,108,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,1,63,false)]) <|
  CertTree.step (.killDeg 10 9 83 false) .leaf),
  ((28757,45579), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((28757,45594), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((28757,45603), CertTree.step (.killDeg 5 9 83 false) .leaf),
  ((28757,45606), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((28757,45609), CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,127,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.killDeg 13 9 127 false) .leaf),
  ((28757,45610), CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.killDeg 13 9 19 false) .leaf),
  ((28757,46115), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,81,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,1,81,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,4,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,2,91,false)]) <|
  CertTree.step (.pairStep 10 15 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 2 [(9,9,false,2,56,false)]) <|
  CertTree.branch 0 12 (CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.killDeg 13 9 19 false) .leaf) (CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.killDeg 12 9 19 false) .leaf)),
  ((28757,267795), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((28757,267811), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 2 9 83 false) .leaf),
  ((28757,528971), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((28757,528986), CertTree.step (.killDeg 4 9 83 false) .leaf),
  ((28757,528995), CertTree.step (.killDeg 5 9 83 false) .leaf),
  ((28757,528998), CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((28757,529001), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,0,88,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 2 [(9,9,false,2,90,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,90,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.killDeg 12 9 26 false) .leaf),
  ((28757,529002), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 2 [(9,9,false,1,83,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,63,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,44,false)]) <|
  CertTree.step (.killDeg 12 9 26 false) .leaf),
  ((28757,529507), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 2 [(9,9,false,1,19,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 10 9 83 false) .leaf),
  ((28757,536619), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,82,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 2 [(9,9,false,1,51,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,2,83,false)]) <|
  CertTree.step (.pairStep 3 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,51,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,21,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,1,24,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 6 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,0,4,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,51,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,2,83,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 2 [(9,9,false,2,24,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,1,49,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 2 [(9,9,false,1,5,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 2 [(9,9,false,2,49,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,0,49,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 2 [(9,9,false,1,5,false)]) <|
  CertTree.branch 0 12 (CertTree.step (.pairStep 1 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,108,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 13 9 19 false) .leaf) (CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,2,19,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,1,122,false)]) <|
  CertTree.step (.killDeg 1 9 92 false) .leaf))]
theorem done28757 : solved ⟨designs[26], ((Equiv.swap 16 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data28757.map Prod.fst) :=
  solved_of_valid (trees := data28757) (by decide +kernel)

def data21187 : Trees := [
  ((21187,42577), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((21187,45589), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((21187,46099), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((21187,271891), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((21187,533077), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((21187,533587), CertTree.step (.killDeg 14 9 51 false) .leaf),
  ((21187,536599), CertTree.step (.killDeg 14 9 51 false) .leaf)]
theorem done21187 : solved ⟨designs[26], ((Equiv.swap 16 18).trans (Equiv.swap 17 19)).trans (Equiv.swap 18 19)⟩ (data21187.map Prod.fst) :=
  solved_of_valid (trees := data21187) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G20
