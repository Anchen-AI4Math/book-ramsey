module

import RamseyPlatformPageCounters

open RamseyCNF RamseyCNF.PlatformPages
open LeapsInBounds.Proofs.BookRamseyCover

#print axioms RamseyCNF.PlatformPages.colorAdj_iff
#print axioms RamseyCNF.PlatformPages.pageCount_eq_common
#print axioms RamseyCNF.PlatformPages.pageCount_zero_of_color_mismatch
#print axioms RamseyCNF.PlatformPages.red_page_condition
#print axioms RamseyCNF.PlatformPages.blue_page_condition

example (G : SimpleGraph (Fin 25)) (caps : PageCaps 3 10 G) :
    (ModelBlock.upper ((canonicalPageInputs (List.finRange 25) false 0 11).map (·,true)) 9).condition
      (graphAssignment (List.finRange 25) (redBit G)) :=
  blue_page_condition G caps (by decide : (0 : Fin 25) ≠ 11)

example (G : SimpleGraph (Fin 25)) (caps : PageCaps 3 10 G) :
    (ModelBlock.upper ((canonicalPageInputs (List.finRange 25) true 7 24).map (·,true)) 2).condition
      (graphAssignment (List.finRange 25) (redBit G)) := red_page_condition G caps 7 24
