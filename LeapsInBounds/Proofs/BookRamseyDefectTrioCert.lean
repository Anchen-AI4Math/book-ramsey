module
public import LeapsInBounds.Proofs.BookRamseyDefectDualNormal
public import LeapsInBounds.Proofs.WeightedEdgeCover
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Dual
set_option maxHeartbeats 50000000
set_option maxRecDepth 16384


open WeightedEdgeCover


namespace Trio

def layout : Layout :=
  ⟨designs[36], ((Equiv.swap 8 18).trans (Equiv.swap 12 19)).trans (Equiv.swap 18 19)⟩

theorem pivots : pivot layout = 8 ∧ partner layout = 12 := by decide +kernel

def options : List ℕ := [49722,49742,49753,49754,51246,51257,51258,51277,51278,51289,51290,98862,98873,98874,98893,98894,98905,98906,100397,100398,100409,100410,100429,100430,100441,100442]

def tree49722 : CertTree :=
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,25,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 2 [(9,9,false,1,46,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,2,76,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,1,15,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,1,15,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.killDeg 17 9 38 false) .leaf

theorem ok49722 : refuted layout 50725 49722 :=
  ⟨by decide +kernel, tree49722, by decide +kernel⟩

def tree49742 : CertTree :=
  CertTree.step (.pairStep 0 1 512 512 2 [(9,9,false,1,30,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,104,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.branch 13 15 (CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,14,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.killDeg 1 9 14 false) .leaf) (CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,1,15,false)]) <|
  CertTree.branch 13 14 (CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,14,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.killDeg 1 9 14 false) .leaf) (CertTree.step (.pairStep 4 13 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,2,92,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 2 [(9,9,false,2,88,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,2,88,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,1,15,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 12 16 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.branch 13 16 (CertTree.step (.pairStep 1 13 512 512 2 [(9,9,false,2,10,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,1,92,false)]) <|
  CertTree.step (.killDeg 1 9 14 false) .leaf) (CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.branch 5 7 (CertTree.branch 7 10 (CertTree.branch 5 8 (CertTree.step (.pairStep 7 8 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,1,72,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.killDeg 9 9 3 false) .leaf) (CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.branch 4 8 (CertTree.step (.pairStep 7 8 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,1,72,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.killDeg 9 9 3 false) .leaf) (CertTree.branch 5 17 (CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.killDeg 1 9 72 false) .leaf) (CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,2,38,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 2 [(9,9,false,2,38,false)]) <|
  CertTree.branch 1 2 (CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.killDeg 2 9 38 false) .leaf) (CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,1,74,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.branch 3 13 (CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 2 9 14 false) .leaf) (CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.branch 0 16 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.branch 0 3 (CertTree.step (.pairStep 2 3 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,1,72,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,1,72,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 7 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.killDeg 16 9 96 false) .leaf) (CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,72,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,1,20,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,23,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 2 [(9,9,false,2,0,true)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.killDeg 8 9 36 false) .leaf)) (CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.killDeg 15 9 14 false) .leaf))))))) (CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,1,72,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,40,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.killDeg 9 9 3 false) .leaf)) (CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,1,91,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.killDeg 6 9 59 false) .leaf))))

theorem ok49742 : refuted layout 50725 49742 :=
  ⟨by decide +kernel, tree49742, by decide +kernel⟩

def tree49753 : CertTree :=
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.killDeg 0 9 28 false) .leaf

theorem ok49753 : refuted layout 50725 49753 :=
  ⟨by decide +kernel, tree49753, by decide +kernel⟩

def tree49754 : CertTree :=
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,29,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,0,104,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,104,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 2 [(9,9,false,1,15,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 2 13 512 512 2 [(9,9,false,2,76,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,1,15,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,1,15,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,2,38,false)]) <|
  CertTree.step (.killDeg 5 9 38 false) .leaf

theorem ok49754 : refuted layout 50725 49754 :=
  ⟨by decide +kernel, tree49754, by decide +kernel⟩

def tree51246 : CertTree :=
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,2,47,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.killDeg 5 9 38 false) .leaf

theorem ok51246 : refuted layout 50725 51246 :=
  ⟨by decide +kernel, tree51246, by decide +kernel⟩

def tree51257 : CertTree :=
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.killDeg 0 9 28 false) .leaf

theorem ok51257 : refuted layout 50725 51257 :=
  ⟨by decide +kernel, tree51257, by decide +kernel⟩

def tree51258 : CertTree :=
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.killDeg 2 9 22 false) .leaf

theorem ok51258 : refuted layout 50725 51258 :=
  ⟨by decide +kernel, tree51258, by decide +kernel⟩

def tree51277 : CertTree :=
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,127,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,127,false)]) <|
  CertTree.step (.killDeg 0 9 15 false) .leaf

theorem ok51277 : refuted layout 50725 51277 :=
  ⟨by decide +kernel, tree51277, by decide +kernel⟩

def tree51278 : CertTree :=
  CertTree.step (.pairStep 0 1 512 512 2 [(9,9,false,1,30,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 1 [(9,9,true,1,116,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,1,116,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,1,15,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,22,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,15,false)]) <|
  CertTree.branch 1 2 (CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,1,15,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,1,15,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.killDeg 17 9 110 false) .leaf) (CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,1,74,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 2 [(9,9,false,1,10,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 2 [(9,9,false,2,74,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,12,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 2 [(9,9,false,1,15,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,1,15,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 2 [(9,9,false,2,112,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 8 16 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 2 [(9,9,false,2,73,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,2,64,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 2 [(9,9,false,2,104,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,1,112,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 3 15 512 512 1 [(9,9,true,1,52,false)]) <|
  CertTree.step (.killDeg 15 9 28 false) .leaf)

theorem ok51278 : refuted layout 50725 51278 :=
  ⟨by decide +kernel, tree51278, by decide +kernel⟩

def tree51289 : CertTree :=
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.killDeg 0 9 28 false) .leaf

theorem ok51289 : refuted layout 50725 51289 :=
  ⟨by decide +kernel, tree51289, by decide +kernel⟩

def tree51290 : CertTree :=
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.killDeg 2 9 22 false) .leaf

theorem ok51290 : refuted layout 50725 51290 :=
  ⟨by decide +kernel, tree51290, by decide +kernel⟩

def tree98862 : CertTree :=
  CertTree.step (.pairStep 0 1 512 512 2 [(9,9,false,1,30,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,2,47,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,2,46,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,100,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,1,46,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,22,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.branch 1 2 (CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 2 [(9,9,false,1,38,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.killDeg 15 9 15 false) .leaf) (CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,78,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 15 false) .leaf)

theorem ok98862 : refuted layout 50725 98862 :=
  ⟨by decide +kernel, tree98862, by decide +kernel⟩

def tree98873 : CertTree :=
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.killDeg 0 9 28 false) .leaf

theorem ok98873 : refuted layout 50725 98873 :=
  ⟨by decide +kernel, tree98873, by decide +kernel⟩

def tree98874 : CertTree :=
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,31,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 15 false) .leaf

theorem ok98874 : refuted layout 50725 98874 :=
  ⟨by decide +kernel, tree98874, by decide +kernel⟩

def tree98893 : CertTree :=
  CertTree.step (.pairStep 0 1 512 512 2 [(9,9,false,1,30,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,1,28,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,24,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,75,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 2 [(9,9,false,1,73,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,127,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,1,9,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,104,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.branch 1 13 (CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 15 false) .leaf) (CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.branch 9 17 (CertTree.step (.pairStep 10 17 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 11 17 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 10 9 23 false) .leaf) (CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.branch 5 8 (CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,38,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,22,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.killDeg 8 9 18 false) .leaf) (CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,1,42,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,103,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.killDeg 3 9 20 false) .leaf)))

theorem ok98893 : refuted layout 50725 98893 :=
  ⟨by decide +kernel, tree98893, by decide +kernel⟩

def tree98894 : CertTree :=
  CertTree.step (.pairStep 0 1 512 512 2 [(9,9,false,1,30,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,98,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,104,false)]) <|
  CertTree.step (.pairStep 9 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,104,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.branch 1 2 (CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 15 false) .leaf) (CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,78,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 15 false) .leaf)

theorem ok98894 : refuted layout 50725 98894 :=
  ⟨by decide +kernel, tree98894, by decide +kernel⟩

def tree98905 : CertTree :=
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.killDeg 0 9 28 false) .leaf

theorem ok98905 : refuted layout 50725 98905 :=
  ⟨by decide +kernel, tree98905, by decide +kernel⟩

def tree98906 : CertTree :=
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,31,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 15 false) .leaf

theorem ok98906 : refuted layout 50725 98906 :=
  ⟨by decide +kernel, tree98906, by decide +kernel⟩

def tree100397 : CertTree :=
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 2 [(9,9,false,1,79,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 5 16 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 2 16 512 512 1 [(9,9,true,2,64,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,1,39,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 11 15 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,1,15,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.killDeg 5 9 15 false) .leaf

theorem ok100397 : refuted layout 50725 100397 :=
  ⟨by decide +kernel, tree100397, by decide +kernel⟩

def tree100398 : CertTree :=
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,2,47,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.killDeg 5 9 38 false) .leaf

theorem ok100398 : refuted layout 50725 100398 :=
  ⟨by decide +kernel, tree100398, by decide +kernel⟩

def tree100409 : CertTree :=
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.killDeg 0 9 28 false) .leaf

theorem ok100409 : refuted layout 50725 100409 :=
  ⟨by decide +kernel, tree100409, by decide +kernel⟩

def tree100410 : CertTree :=
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.killDeg 2 9 22 false) .leaf

theorem ok100410 : refuted layout 50725 100410 :=
  ⟨by decide +kernel, tree100410, by decide +kernel⟩

def tree100429 : CertTree :=
  CertTree.step (.pairStep 0 1 512 512 2 [(9,9,false,1,30,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,1,28,false)]) <|
  CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,1,79,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,24,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 1 [(9,9,true,1,75,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,2,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 2 [(9,9,false,1,73,false)]) <|
  CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,1,48,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 2 [(9,9,false,1,9,false)]) <|
  CertTree.step (.pairStep 0 17 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 1 17 512 512 2 [(9,9,false,2,30,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 12 512 512 1 [(9,9,true,0,22,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,98,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,0,36,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 5 12 512 512 1 [(9,9,true,1,22,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,0,14,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 11 16 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,0,18,false)]) <|
  CertTree.step (.pairStep 12 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 1 [(9,9,true,2,30,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.branch 1 13 (CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 13 16 512 512 2 [(9,9,false,1,14,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 15 16 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.killDeg 15 9 15 false) .leaf) (CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 7 12 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 8 12 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 2 [(9,9,false,1,104,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 8 512 512 2 [(9,9,false,2,104,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.branch 0 9 (CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.killDeg 10 9 22 false) .leaf) (CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,1,0,true)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,1,34,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.killDeg 2 9 54 false) .leaf))

theorem ok100429 : refuted layout 50725 100429 :=
  ⟨by decide +kernel, tree100429, by decide +kernel⟩

def tree100430 : CertTree :=
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,30,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,127,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,1,24,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,98,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 2 [(9,9,false,1,126,false)]) <|
  CertTree.step (.pairStep 3 13 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 7 17 512 512 2 [(9,9,false,2,127,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 2 [(9,9,false,2,28,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 0 9 98 false) .leaf

theorem ok100430 : refuted layout 50725 100430 :=
  ⟨by decide +kernel, tree100430, by decide +kernel⟩

def tree100441 : CertTree :=
  CertTree.step (.killDeg 0 9 127 false) .leaf

theorem ok100441 : refuted layout 50725 100441 :=
  ⟨by decide +kernel, tree100441, by decide +kernel⟩

def tree100442 : CertTree :=
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,72,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,0,65,false)]) <|
  CertTree.step (.pairStep 1 16 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.killDeg 1 9 61 false) .leaf

theorem ok100442 : refuted layout 50725 100442 :=
  ⟨by decide +kernel, tree100442, by decide +kernel⟩

theorem all (Y : ℕ) (hy : Y ∈ options) : refuted layout 50725 Y := by
  simp only [options,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok49722
  · exact ok49742
  · exact ok49753
  · exact ok49754
  · exact ok51246
  · exact ok51257
  · exact ok51258
  · exact ok51277
  · exact ok51278
  · exact ok51289
  · exact ok51290
  · exact ok98862
  · exact ok98873
  · exact ok98874
  · exact ok98893
  · exact ok98894
  · exact ok98905
  · exact ok98906
  · exact ok100397
  · exact ok100398
  · exact ok100409
  · exact ok100410
  · exact ok100429
  · exact ok100430
  · exact ok100441
  · exact ok100442
#print axioms all
end Trio

end Five.Dual
end LeapsInBounds.Proofs.BookRamseyDefectQuotient

