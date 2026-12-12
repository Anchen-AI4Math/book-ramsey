module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G00
open WeightedEdgeCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def data26663 : Trees := [
  ((26663,49741), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,49931), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,53323), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,82509), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,82699), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,86091), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,98861), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,98893), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,99079), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,99083), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,102443), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,102471), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,102475), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,148043), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,164395), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,164423), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,164427), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,197163), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,197191), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,197195), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,295439), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,328207), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,557135), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((26663,589903), CertTree.step (.killDeg 11 9 47 false) .leaf)]
theorem done26663 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data26663.map Prod.fst) :=
  solved_of_valid (trees := data26663) (by decide +kernel)

def data22627 : Trees := [
  ((22627,49709), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((22627,49927), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((22627,82477), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((22627,82695), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((22627,98861), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((22627,99079), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((22627,164391), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((22627,197159), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((22627,279055), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((22627,295439), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((22627,328207), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((22627,557103), CertTree.step (.killDeg 11 9 43 false) .leaf),
  ((22627,589871), CertTree.step (.killDeg 11 9 43 false) .leaf)]
theorem done22627 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data22627.map Prod.fst) :=
  solved_of_valid (trees := data22627) (by decide +kernel)

def data18211 : Trees := [
  ((18211,49741), CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.killDeg 6 9 12 false) .leaf),
  ((18211,53319), CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.killDeg 6 9 12 false) .leaf),
  ((18211,82509), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((18211,86087), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((18211,98861), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((18211,98893), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((18211,102439), CertTree.step (.killDeg 16 9 127 false) .leaf),
  ((18211,102471), CertTree.step (.killDeg 11 9 126 false) .leaf),
  ((18211,164423), CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 6 15 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.killDeg 6 9 12 false) .leaf),
  ((18211,197191), CertTree.step (.killDeg 16 9 87 false) .leaf),
  ((18211,295439), CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 2 7 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.pairStep 3 7 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.killDeg 7 9 28 false) .leaf),
  ((18211,328207), CertTree.step (.killDeg 16 9 85 false) .leaf),
  ((18211,540751), CertTree.step (.pairStep 0 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 3 6 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.killDeg 6 9 28 false) .leaf),
  ((18211,557103), CertTree.step (.pairStep 0 5 512 512 1 [(9,9,true,2,101,false)]) <|
  CertTree.step (.pairStep 1 5 512 512 1 [(9,9,true,2,101,false)]) <|
  CertTree.step (.pairStep 2 5 512 512 1 [(9,9,true,2,103,false)]) <|
  CertTree.step (.pairStep 3 5 512 512 1 [(9,9,true,2,103,false)]) <|
  CertTree.step (.pairStep 5 15 512 512 1 [(9,9,true,0,69,false)]) <|
  CertTree.step (.killDeg 5 9 13 false) .leaf),
  ((18211,557135), CertTree.step (.killDeg 8 9 127 false) .leaf),
  ((18211,589871), CertTree.step (.killDeg 16 9 92 false) .leaf),
  ((18211,589903), CertTree.step (.killDeg 11 9 126 false) .leaf)]
theorem done18211 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data18211.map Prod.fst) :=
  solved_of_valid (trees := data18211) (by decide +kernel)

def data19235 : Trees := [
  ((19235,49741), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,50221), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,50253), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,53319), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,82509), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,82989), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,83021), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,86087), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,98861), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,98893), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,99373), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,99405), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,99591), CertTree.step (.killDeg 8 9 1 false) .leaf),
  ((19235,102439), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,102471), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,148551), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,164423), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,164903), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,164935), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,197191), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,197671), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,197703), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,279567), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,295439), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,295951), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,328207), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,328719), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,540751), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,557103), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,557135), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,589871), CertTree.step (.killDeg 11 9 47 false) .leaf),
  ((19235,589903), CertTree.step (.killDeg 11 9 47 false) .leaf)]
theorem done19235 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data19235.map Prod.fst) :=
  solved_of_valid (trees := data19235) (by decide +kernel)

def data18085 : Trees := [
  ((18085,557147), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.killDeg 0 9 127 false) .leaf)]
theorem done18085 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data18085.map Prod.fst) :=
  solved_of_valid (trees := data18085) (by decide +kernel)

def data524967 : Trees := [
  ((524967,50265), CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,0,96,false)]) <|
  CertTree.step (.killDeg 0 9 127 false) .leaf)]
theorem done524967 : solved ⟨designs[0], ((Equiv.swap 4 18).trans (Equiv.swap 7 19)).trans (Equiv.swap 18 19)⟩ (data524967.map Prod.fst) :=
  solved_of_valid (trees := data524967) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five.Dual.Grid.G00
