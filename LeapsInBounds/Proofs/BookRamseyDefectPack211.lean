module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data21067 : Trees := [
  ((21067,25797), CertTree.step (.killDeg 14 9 115 false) .leaf),
  ((21067,38085), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21067,41669), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,99,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21067,41676), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((21067,42179), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21067,42181), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,98,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21067,45141), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,63,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((21067,45148), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((21067,45191), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21067,45197), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((21067,263877), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21067,267349), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,63,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,106,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21067,267399), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21067,270933), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,63,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((21067,270940), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((21067,270983), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21067,270989), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((21067,271431), CertTree.step (.killDeg 10 9 91 false) .leaf),
  ((21067,271443), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,63,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,98,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21067,271445), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,63,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.killDeg 3 9 98 false) .leaf),
  ((21067,271495), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21067,274455), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 2 [(9,9,false,1,63,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((21067,274461), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((21067,532679), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((21067,532685), CertTree.step (.killDeg 3 9 51 false) .leaf)]
theorem done21067 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data21067.map Prod.fst) :=
  solved_of_valid (trees := data21067) (by decide +kernel)

def data21081 : Trees := [
  ((21081,21702), CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((21081,25286), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((21081,25795), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,0,33,false)]) <|
  CertTree.step (.pairStep 3 12 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 4 12 512 512 1 [(9,9,true,0,42,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 2 [(9,9,false,2,27,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 2 [(9,9,false,2,89,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 2 [(9,9,false,2,80,false)]) <|
  CertTree.step (.pairStep 3 8 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.killDeg 3 9 80 false) .leaf),
  ((21081,25798), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((21081,28807), CertTree.step (.killDeg 14 9 83 false) .leaf),
  ((21081,28814), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21081,37574), CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21081,38083), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,127,false)]) <|
  CertTree.step (.killDeg 10 9 27 false) .leaf),
  ((21081,38086), CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((21081,41667), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21081,41670), CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21081,41674), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21081,42179), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,127,false)]) <|
  CertTree.step (.killDeg 10 9 27 false) .leaf),
  ((21081,42182), CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((21081,45127), CertTree.step (.killDeg 15 9 83 false) .leaf),
  ((21081,45134), CertTree.step (.killDeg 3 9 83 false) .leaf),
  ((21081,45142), CertTree.step (.killDeg 4 9 115 false) .leaf),
  ((21081,45191), CertTree.step (.pairStep 0 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 1 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 15 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,0,44,false)]) <|
  CertTree.step (.pairStep 12 15 512 512 1 [(9,9,true,1,83,false)]) <|
  CertTree.step (.pairStep 13 15 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 15 9 19 false) .leaf),
  ((21081,45195), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21081,45198), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((21081,263875), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,85,false)]) <|
  CertTree.step (.killDeg 10 9 27 false) .leaf),
  ((21081,263878), CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((21081,266887), CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 85 false) .leaf),
  ((21081,266894), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21081,267335), CertTree.step (.killDeg 10 9 91 false) .leaf),
  ((21081,267350), CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((21081,267399), CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((21081,270919), CertTree.step (.killDeg 16 9 83 false) .leaf),
  ((21081,270926), CertTree.step (.killDeg 3 9 83 false) .leaf),
  ((21081,270934), CertTree.step (.killDeg 4 9 115 false) .leaf),
  ((21081,270983), CertTree.step (.pairStep 4 7 512 512 2 [(9,9,false,2,85,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 16 9 85 false) .leaf),
  ((21081,270987), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21081,270990), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((21081,271431), CertTree.step (.killDeg 10 9 91 false) .leaf),
  ((21081,271443), CertTree.step (.pairStep 0 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 4 10 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.killDeg 10 9 21 false) .leaf),
  ((21081,271446), CertTree.step (.killDeg 4 9 115 false) .leaf),
  ((21081,271495), CertTree.step (.pairStep 1 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.killDeg 10 9 63 false) .leaf),
  ((21081,274447), CertTree.step (.killDeg 3 9 83 false) .leaf),
  ((21081,274455), CertTree.step (.killDeg 4 9 115 false) .leaf),
  ((21081,274462), CertTree.step (.killDeg 3 9 99 false) .leaf),
  ((21081,528583), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 5 9 21 false) .leaf),
  ((21081,528590), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21081,532679), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,80,false)]) <|
  CertTree.step (.killDeg 5 9 21 false) .leaf),
  ((21081,532683), CertTree.step (.killDeg 3 9 113 false) .leaf),
  ((21081,532686), CertTree.step (.killDeg 3 9 99 false) .leaf)]
theorem done21081 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data21081.map Prod.fst) :=
  solved_of_valid (trees := data21081) (by decide +kernel)

def data28695 : Trees := [
  ((28695,21193), CertTree.step (.killDeg 14 9 113 false) .leaf),
  ((28695,37571), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((28695,37577), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((28695,38083), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((28695,263875), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 4 9 21 false) .leaf),
  ((28695,266827), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,21,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 3 9 24 false) .leaf),
  ((28695,266841), CertTree.step (.killDeg 4 9 51 false) .leaf),
  ((28695,266891), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,81,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,21,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,1,85,false)]) <|
  CertTree.step (.killDeg 3 9 24 false) .leaf),
  ((28695,528587), CertTree.step (.pairStep 0 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 3 4 512 512 1 [(9,9,true,2,21,false)]) <|
  CertTree.step (.killDeg 3 9 88 false) .leaf)]
theorem done28695 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data28695.map Prod.fst) :=
  solved_of_valid (trees := data28695) (by decide +kernel)

def data28687 : Trees := [
  ((28687,37571), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((28687,37577), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((28687,38083), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((28687,263875), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((28687,266835), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf),
  ((28687,266841), CertTree.step (.killDeg 3 9 51 false) .leaf),
  ((28687,267347), CertTree.step (.pairStep 0 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 1 3 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 3 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 3 9 26 false) .leaf)]
theorem done28687 : solved ⟨designs[27], ((Equiv.swap 5 18).trans (Equiv.swap 16 19)).trans (Equiv.swap 18 19)⟩ (data28687.map Prod.fst) :=
  solved_of_valid (trees := data28687) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G21
