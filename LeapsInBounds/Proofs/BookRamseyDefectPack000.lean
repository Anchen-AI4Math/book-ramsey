module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G00
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data18021 : Trees := [
  ((18021,49931), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 18 false) .leaf),
  ((18021,53291), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,2,127,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 18 false) .leaf),
  ((18021,82699), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((18021,86059), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((18021,98862), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((18021,99079), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((18021,99083), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((18021,102439), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((18021,102443), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((18021,164395), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,2,127,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 18 false) .leaf),
  ((18021,197163), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((18021,295439), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,2,99,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,99,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 2 9 19 false) .leaf),
  ((18021,328207), CertTree.step (.killDeg 16 9 85 false) .leaf),
  ((18021,557103), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,2,99,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,1,99,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,1,103,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 2 9 19 false) .leaf),
  ((18021,589871), CertTree.step (.killDeg 16 9 92 false) .leaf)]
theorem done18021 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data18021.map Prod.fst) :=
  solved_of_valid (trees := data18021) (by decide +kernel)

def data524903 : Trees := [
  ((524903,49931), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((524903,50221), CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 127 false) .leaf),
  ((524903,50439), CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,1,51,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 2 9 71 false) .leaf),
  ((524903,50443), CertTree.step (.killDeg 8 9 127 false) .leaf),
  ((524903,53291), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((524903,82699), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((524903,82989), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((524903,83207), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((524903,83211), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((524903,86059), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((524903,148523), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 26 false) .leaf),
  ((524903,197675), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((524903,279567), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,2,99,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,2,99,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 2 9 19 false) .leaf),
  ((524903,328719), CertTree.step (.killDeg 16 9 85 false) .leaf)]
theorem done524903 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data524903.map Prod.fst) :=
  solved_of_valid (trees := data524903) (by decide +kernel)

def data263719 : Trees := [
  ((263719,49741), CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 127 false) .leaf),
  ((263719,49931), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 18 false) .leaf),
  ((263719,53291), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 18 false) .leaf),
  ((263719,53319), CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((263719,53323), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((263719,82509), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((263719,82699), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((263719,86059), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((263719,86087), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((263719,86091), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((263719,148043), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 18 false) .leaf),
  ((263719,197195), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((263719,540751), CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((263719,589903), CertTree.step (.killDeg 16 9 92 false) .leaf)]
theorem done263719 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data263719.map Prod.fst) :=
  solved_of_valid (trees := data263719) (by decide +kernel)

def data25127 : Trees := [
  ((25127,50253), CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.killDeg 2 9 127 false) .leaf),
  ((25127,50443), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,2,77,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,1,47,false)]) <|
  CertTree.step (.killDeg 2 9 18 false) .leaf),
  ((25127,53323), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 2 9 18 false) .leaf),
  ((25127,83021), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((25127,83211), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((25127,86091), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((25127,98893), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((25127,99083), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((25127,99373), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((25127,99405), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((25127,99591), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((25127,99595), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((25127,102443), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((25127,102471), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((25127,102475), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((25127,148555), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 2 9 18 false) .leaf),
  ((25127,164427), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 2 9 18 false) .leaf),
  ((25127,164907), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,34,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 2 9 18 false) .leaf),
  ((25127,164935), CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((25127,164939), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((25127,197195), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((25127,197675), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((25127,197703), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((25127,197707), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((25127,295951), CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,2,99,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 1 [(9,9,true,2,99,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 2 [(9,9,false,1,123,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,0,35,false)]) <|
  CertTree.step (.killDeg 2 9 23 false) .leaf),
  ((25127,328719), CertTree.step (.killDeg 16 9 85 false) .leaf),
  ((25127,557135), CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.killDeg 2 9 51 false) .leaf),
  ((25127,589903), CertTree.step (.killDeg 16 9 92 false) .leaf)]
theorem done25127 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data25127.map Prod.fst) :=
  solved_of_valid (trees := data25127) (by decide +kernel)

def data21091 : Trees := [
  ((21091,50221), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,2,101,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,1,101,false)]) <|
  CertTree.step (.pairStep 5 9 512 512 2 [(9,9,false,1,95,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.killDeg 5 9 45 false) .leaf),
  ((21091,50439), CertTree.step (.pairStep 0 8 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,2,71,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,2,28,false)]) <|
  CertTree.step (.killDeg 8 9 71 false) .leaf),
  ((21091,82989), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((21091,83207), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((21091,98861), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((21091,99079), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((21091,99373), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((21091,99591), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((21091,164903), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,2,101,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,2,101,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 4 5 512 512 2 [(9,9,false,2,101,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,1,101,false)]) <|
  CertTree.step (.pairStep 5 7 512 512 1 [(9,9,true,1,28,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.killDeg 5 9 11 false) .leaf),
  ((21091,197671), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((21091,279567), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.killDeg 7 9 28 false) .leaf),
  ((21091,295439), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.killDeg 7 9 28 false) .leaf),
  ((21091,295951), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((21091,328207), CertTree.step (.killDeg 16 9 85 false) .leaf),
  ((21091,328719), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((21091,557103), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,2,101,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,2,101,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.killDeg 5 9 13 false) .leaf),
  ((21091,589871), CertTree.step (.killDeg 16 9 92 false) .leaf)]
theorem done21091 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data21091.map Prod.fst) :=
  solved_of_valid (trees := data21091) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G00
