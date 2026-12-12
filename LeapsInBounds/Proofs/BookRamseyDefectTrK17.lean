module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K17
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 17 t) (st : Stable 17 t) (hn : ¬ Canon 17 t)
include h in
private theorem c0 : Cut (flags t) 84 0 := h.colCut 0 0 (by decide +kernel)
include h in
private theorem c1 : Cut (flags t) 12800 0 := h.colCut 1 1 (by decide +kernel)
include h in
private theorem c2 : Cut (flags t) 0 918020 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c3 : Cut (flags t) 0 1835524 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c4 : Cut (flags t) 393220 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c5 : Cut (flags t) 1310724 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c6 : Cut (flags t) 1441792 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c7 : Cut (flags t) 0 100795400 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c8 : Cut (flags t) 0 167904264 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c9 : Cut (flags t) 0 201458696 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c10 : Cut (flags t) 0 234882056 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c11 : Cut (flags t) 0 235012104 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c12 : Cut (flags t) 0 8623753232 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c13 : Cut (flags t) 0 17213687824 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 0 25803360272 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 0 25803620368 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 0 25803622400 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 33816592 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 17180131344 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 17213685760 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 25803358208 0 := h.colCut 4 2 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 0 8657571872 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 0 2207680827392 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 2199023783936 0 := h.colCut 5 1 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 2207680299008 0 := h.colCut 5 2 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 0 135274560 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 0 17180926016 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 0 17314095168 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 0 2199157481536 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 0 2216203132992 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c30 : Cut (flags t) 0 17315135552 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c31 : Cut (flags t) 0 2199158521920 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c32 : Cut (flags t) 0 2216204173376 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 0 2216337342528 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c34 : Cut (flags t) 0 17315143680 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c35 : Cut (flags t) 0 2199158530048 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c36 : Cut (flags t) 0 2216204181504 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c37 : Cut (flags t) 0 2216337350656 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c38 : Cut (flags t) 0 2216338391040 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c39 : Cut (flags t) 135266368 0 := h.colCut 6 0 (by decide +kernel)
include h in
private theorem c40 : Cut (flags t) 17180917824 0 := h.colCut 6 0 (by decide +kernel)
include h in
private theorem c41 : Cut (flags t) 2199024312320 0 := h.colCut 6 1 (by decide +kernel)
include h in
private theorem c42 : Cut (flags t) 2216337342464 0 := h.colCut 6 2 (by decide +kernel)
include h in
private theorem c43 : Cut (flags t) 396800 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c44 : Cut (flags t) 67114018 0 := h.pairCut 1 5 (by decide +kernel)
include h in
private theorem c45 : Cut (flags t) 1048644 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c46 : Cut (flags t) 1057280 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c47 : Cut (flags t) 135397376 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c48 : Cut (flags t) 17181179904 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c49 : Cut (flags t) 2199024828416 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c50 : Cut (flags t) 33557504 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c51 : Cut (flags t) 33947648 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c52 : Cut (flags t) 8690597888 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c53 : Cut (flags t) 134226944 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c54 : Cut (flags t) 2199224582144 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c55 : Cut (flags t) 17179869264 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c56 : Cut (flags t) 17179879424 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c57 : Cut (flags t) 2224793059328 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c58 : Cut (flags t) 2199023255648 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c59 : Cut (flags t) 2199023267840 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c60 : Cut (flags t) 8 16 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c61 : Cut (flags t) 1024 2072 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c62 : Cut (flags t) 134144 262168 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c63 : Cut (flags t) 67505152 8589934616 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h in
private theorem c64 : Cut (flags t) 15360 0 := h.momentCut {3,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c65 : Cut (flags t) 33554448 0 := h.momentCut {0,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c66 : Cut (flags t) 34734080 0 := h.momentCut {2,3,4,6} {0} (1) (by decide +kernel)
include hn in
private theorem c67 : Cut (flags t) 68298864 2224961623566 := reject hn (by decide +kernel)
include h in
private theorem c68 : Cut (flags t) 68299888 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c69 : Cut (flags t) 80 2207613190176 := h.momentCut {0,4,6} {0} (1) (by decide +kernel)
include hn in
private theorem c70 : Cut (flags t) 68302960 2224961619470 := reject hn (by decide +kernel)
include h in
private theorem c71 : Cut (flags t) 1310800 0 := h.momentCut {0,2,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c72 : Cut (flags t) 1310720 2207613714432 := h.momentCut {2,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c73 : Cut (flags t) 1572864 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c74 : Cut (flags t) 68955200 2224960967230 := reject hn (by decide +kernel)
include h in
private theorem c75 : Cut (flags t) 68955232 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c76 : Cut (flags t) 34865152 0 := h.momentCut {2,3,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c77 : Cut (flags t) 134610944 0 := h.momentCut {2,3,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c78 : Cut (flags t) 134217808 0 := h.momentCut {0,3,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c79 : Cut (flags t) 24 0 := h.momentCut {0,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c80 : Cut (flags t) 167772160 0 := h.momentCut {3,4,6} {0,2} (1) (by decide +kernel)
include h in
private theorem c81 : Cut (flags t) 201326592 1703936 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c82 : Cut (flags t) 202123328 2224827799102 := reject hn (by decide +kernel)
include h in
private theorem c83 : Cut (flags t) 8258 2199023259680 := h.momentCut {0,1,6} {0} (1) (by decide +kernel)
include hn in
private theorem c84 : Cut (flags t) 202123332 2224827799098 := reject hn (by decide +kernel)
include h in
private theorem c85 : Cut (flags t) 201326688 25803358224 := h.momentCut {0,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c86 : Cut (flags t) 272896 0 := h.momentCut {1,2,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c87 : Cut (flags t) 528384 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c88 : Cut (flags t) 202127426 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c89 : Cut (flags t) 202127428 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c90 : Cut (flags t) 202385460 2224827536970 := reject hn (by decide +kernel)
include h in
private theorem c91 : Cut (flags t) 202385462 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c92 : Cut (flags t) 201326592 104 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c93 : Cut (flags t) 202389556 2224827532874 := reject hn (by decide +kernel)
include h in
private theorem c94 : Cut (flags t) 135528448 0 := h.momentCut {2,3,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c95 : Cut (flags t) 8589934704 0 := h.momentCut {0,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c96 : Cut (flags t) 1056768 17180133376 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c97 : Cut (flags t) 8591649872 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c98 : Cut (flags t) 8657043456 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c99 : Cut (flags t) 1048640 2199023779872 := h.momentCut {0,2,6} {0} (1) (by decide +kernel)
include hn in
private theorem c100 : Cut (flags t) 8658233440 2216371688990 := reject hn (by decide +kernel)
include h in
private theorem c101 : Cut (flags t) 1056834 0 := h.momentCut {0,1,2,6} ∅ (1) (by decide +kernel)
include h in
private theorem c102 : Cut (flags t) 8658237536 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c103 : Cut (flags t) 8658365536 2216371556894 := reject hn (by decide +kernel)
include hn in
private theorem c104 : Cut (flags t) 8658627664 2216371294766 := reject hn (by decide +kernel)
include h in
private theorem c105 : Cut (flags t) 8658627680 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c106 : Cut (flags t) 8658757712 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c107 : Cut (flags t) 8658757728 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c108 : Cut (flags t) 134348868 0 := h.momentCut {0,2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c109 : Cut (flags t) 134348800 2199090888704 := h.momentCut {2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c110 : Cut (flags t) 134217792 2199090364448 := h.momentCut {0,3,6} {0} (1) (by decide +kernel)
include hn in
private theorem c111 : Cut (flags t) 8724818016 2216305104414 := reject hn (by decide +kernel)
include h in
private theorem c112 : Cut (flags t) 10306 1311236 := h.momentCut {0,1,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c113 : Cut (flags t) 8724818528 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c114 : Cut (flags t) 8724822112 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c115 : Cut (flags t) 8791261184 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c116 : Cut (flags t) 17181048832 0 := h.momentCut {2,3,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c117 : Cut (flags t) 17180917780 0 := h.momentCut {0,2,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c118 : Cut (flags t) 1572864 100 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c119 : Cut (flags t) 1056768 70 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c120 : Cut (flags t) 17248560178 2207781362252 := reject hn (by decide +kernel)
include h in
private theorem c121 : Cut (flags t) 17314086912 0 := h.momentCut {3,4,6} {0,2} (1) (by decide +kernel)
include h in
private theorem c122 : Cut (flags t) 25836912640 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c123 : Cut (flags t) 2199023779840 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c124 : Cut (flags t) 2199023263744 25769805824 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c125 : Cut (flags t) 2199024184384 26005738046 := reject hn (by decide +kernel)
include h in
private theorem c126 : Cut (flags t) 2199024184400 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c127 : Cut (flags t) 2199024304128 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c128 : Cut (flags t) 2199090506320 25939416110 := reject hn (by decide +kernel)
include h in
private theorem c129 : Cut (flags t) 8770 0 := h.momentCut {0,1,2,6} ∅ (1) (by decide +kernel)
include h in
private theorem c130 : Cut (flags t) 140800 0 := h.momentCut {1,2,3,6} {1} (1) (by decide +kernel)
include h in
private theorem c131 : Cut (flags t) 2199090364416 1703936 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c132 : Cut (flags t) 2199090767936 25939154494 := reject hn (by decide +kernel)
include h in
private theorem c133 : Cut (flags t) 8258 134218760 := h.momentCut {0,1,6} {1} (1) (by decide +kernel)
include h in
private theorem c134 : Cut (flags t) 262160 8590458912 := h.momentCut {0,2,4} {0} (1) (by decide +kernel)
include hn in
private theorem c135 : Cut (flags t) 2199091162176 25938760254 := reject hn (by decide +kernel)
include h in
private theorem c136 : Cut (flags t) 2199091162178 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c137 : Cut (flags t) 2199091162180 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c138 : Cut (flags t) 2199091162192 25938760238 := reject hn (by decide +kernel)
include h in
private theorem c139 : Cut (flags t) 2199091019776 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c140 : Cut (flags t) 1048640 8706 := h.momentCut {0,2,6} {0} (1) (by decide +kernel)
include hn in
private theorem c141 : Cut (flags t) 2199091678274 25938244156 := reject hn (by decide +kernel)
include h in
private theorem c142 : Cut (flags t) 1313280 0 := h.momentCut {1,2,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c143 : Cut (flags t) 2199091682370 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c144 : Cut (flags t) 2199123918848 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c145 : Cut (flags t) 131076 1538 := h.momentCut {0,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c146 : Cut (flags t) 2199157614646 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c147 : Cut (flags t) 8704 70 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c148 : Cut (flags t) 2199157615154 25872307276 := reject hn (by decide +kernel)
include h in
private theorem c149 : Cut (flags t) 2199157615156 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c150 : Cut (flags t) 2199157473280 1703936 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c151 : Cut (flags t) 2199158262848 25871659582 := reject hn (by decide +kernel)
include hn in
private theorem c152 : Cut (flags t) 2199158262850 25871659580 := reject hn (by decide +kernel)
include h in
private theorem c153 : Cut (flags t) 68 8706 := h.momentCut {0,2,6} {0} (1) (by decide +kernel)
include h in
private theorem c154 : Cut (flags t) 2199158262854 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c155 : Cut (flags t) 524800 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c156 : Cut (flags t) 2199158263362 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c157 : Cut (flags t) 2199158263364 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c158 : Cut (flags t) 2207613594688 17416327742 := reject hn (by decide +kernel)
include h in
private theorem c159 : Cut (flags t) 11266 0 := h.momentCut {0,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c160 : Cut (flags t) 2207613190224 234881032 := h.momentCut {0,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c161 : Cut (flags t) 2207614118976 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c162 : Cut (flags t) 2207646744576 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c163 : Cut (flags t) 2207747407872 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c164 : Cut (flags t) 2216203124736 1835008 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c165 : Cut (flags t) 17180262400 0 := h.momentCut {2,3,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c166 : Cut (flags t) 2199023779840 100 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c167 : Cut (flags t) 2199023263744 98 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c168 : Cut (flags t) 2216203789334 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c169 : Cut (flags t) 2216203124784 234881032 := h.momentCut {0,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c170 : Cut (flags t) 17213423616 0 := h.momentCut {3,4,6} {0,2} (1) (by decide +kernel)
include h in
private theorem c171 : Cut (flags t) 2216270233600 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h st in
private theorem c172 : Cut (flags t) 8 0 := propagate (add 4 (c60 h st) (add 0 (c79 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c173 : Cut (flags t) 132096 8623751184 := propagate (add 3 (c172 h st) (add 11 (c12 h) (add 0 (c62 h st) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c174 : Cut (flags t) 2216203124736 0 := propagate (add 3 (c172 h st) (add 27 (c42 h) (add 33 (c57 h) (add 25 (c170 h) (add 26 (c171 h) (add 10 (c10 h) (add 17 (c11 h) (add 20 (c116 h) (add 18 (c165 h) (add 19 (c164 h) (add 4 (c173 h st) (add 6 (c55 h) (add 5 (c169 h) (add 13 (c25 h) (add 2 (c166 h) (add 1 (c167 h) (add 0 (c168 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c175 : Cut (flags t) 2199023255552 8791523328 := propagate (add 34 (c174 h st) (add 19 (c123 h) (add 20 (c127 h) (add 6 (c30 h) (add 13 (c34 h) (add 5 (c58 h) (add 12 (c59 h) (add 0 (c21 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c176 : Cut (flags t) 2199024184384 26005738022 := propagate (add 3 (c172 h st) (add 4 (c125 hn) (add 0 (c126 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c177 : Cut (flags t) 2199023255552 8824815616 := propagate (add 3 (c172 h st) (add 18 (c175 h st) (add 34 (c174 h st) (add 10 (c10 h) (add 17 (c11 h) (add 20 (c6 h) (add 2 (c4 h) (add 6 (c30 h) (add 13 (c34 h) (add 5 (c58 h) (add 12 (c59 h) (add 11 (c124 h) (add 9 (c130 h) (add 1 (c159 h) (add 19 (c21 h) (add 0 (c176 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c178 : Cut (flags t) 2199023255552 8791261184 := propagate (add 3 (c172 h st) (add 18 (c175 h st) (add 25 (c177 h st hn) (add 4 (c17 h) (add 17 (c51 h) (add 10 (c9 h) (add 11 (c50 h) (add 0 (c61 h st) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c179 : Cut (flags t) 2199023518720 8724154368 := propagate (add 3 (c172 h st) (add 34 (c174 h st) (add 4 (c61 h st) (add 13 (c124 h) (add 6 (c27 h) (add 20 (c34 h) (add 0 (c71 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c180 : Cut (flags t) 2199023517776 8724283392 := propagate (add 3 (c172 h st) (add 26 (c178 h st hn) (add 25 (c144 h) (add 10 (c8 h) (add 11 (c179 h st) (add 34 (c174 h st) (add 5 (c58 h) (add 2 (c0 h) (add 20 (c71 h) (add 19 (c134 h) (add 13 (c34 h) (add 12 (c23 h) (add 1 (c136 h) (add 9 (c86 h) (add 0 (c138 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c181 : Cut (flags t) 2199023255552 134217792 := propagate (add 34 (c174 h st) (add 13 (c27 h) (add 20 (c30 h) (add 0 (c41 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c182 : Cut (flags t) 2199091678274 25938240052 := propagate (add 3 (c172 h st) (add 12 (c141 hn) (add 0 (c143 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c183 : Cut (flags t) 2199024566272 8724283392 := propagate (add 3 (c172 h st) (add 26 (c178 h st hn) (add 25 (c144 h) (add 10 (c8 h) (add 11 (c179 h st) (add 6 (c181 h st) (add 4 (c180 h st hn) (add 5 (c58 h) (add 34 (c174 h st) (add 13 (c41 h) (add 19 (c49 h) (add 2 (c5 h) (add 9 (c142 h) (add 1 (c140 h) (add 0 (c182 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c184 : Cut (flags t) 2199023517696 8724283392 := propagate (add 3 (c172 h st) (add 6 (c181 h st) (add 5 (c58 h) (add 26 (c178 h st hn) (add 25 (c144 h) (add 34 (c174 h st) (add 10 (c8 h) (add 4 (c180 h st hn) (add 11 (c179 h st) (add 20 (c183 h st hn) (add 13 (c34 h) (add 19 (c131 h) (add 12 (c59 h) (add 1 (c159 h) (add 9 (c86 h) (add 2 (c137 h) (add 0 (c135 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c185 : Cut (flags t) 2199090767936 25939154484 := propagate (add 3 (c172 h st) (add 1 (c132 hn) (add 0 (c133 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c186 : Cut (flags t) 2199023517696 8724152320 := propagate (add 3 (c172 h st) (add 6 (c181 h st) (add 5 (c58 h) (add 26 (c178 h st hn) (add 25 (c144 h) (add 34 (c174 h st) (add 17 (c184 h st hn) (add 19 (c139 h) (add 20 (c6 h) (add 2 (c4 h) (add 4 (c134 h) (add 13 (c34 h) (add 11 (c14 h) (add 12 (c59 h) (add 9 (c86 h) (add 10 (c63 h st) (add 0 (c185 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c187 : Cut (flags t) 2199023255552 8724152320 := propagate (add 3 (c172 h st) (add 34 (c174 h st) (add 26 (c178 h st hn) (add 25 (c144 h) (add 6 (c181 h st) (add 5 (c58 h) (add 18 (c186 h st hn) (add 4 (c15 h) (add 11 (c16 h) (add 19 (c123 h) (add 20 (c127 h) (add 2 (c0 h) (add 9 (c3 h) (add 13 (c34 h) (add 17 (c131 h) (add 12 (c1 h) (add 10 (c130 h) (add 1 (c129 h) (add 0 (c128 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c188 : Cut (flags t) 2199023255552 8590196740 := propagate (add 3 (c172 h st) (add 34 (c174 h st) (add 19 (c123 h) (add 27 (c187 h st hn) (add 26 (c54 h) (add 25 (c80 h) (add 4 (c15 h) (add 6 (c78 h) (add 20 (c127 h) (add 13 (c26 h) (add 12 (c59 h) (add 5 (c21 h) (add 10 (c53 h) (add 17 (c150 h) (add 11 (c16 h) (add 9 (c3 h) (add 1 (c147 h) (add 0 (c148 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c189 : Cut (flags t) 2199023255552 8590196736 := propagate (add 27 (c187 h st hn) (add 25 (c80 h) (add 26 (c54 h) (add 34 (c174 h st) (add 4 (c15 h) (add 11 (c16 h) (add 19 (c123 h) (add 20 (c127 h) (add 6 (c78 h) (add 17 (c150 h) (add 13 (c26 h) (add 12 (c59 h) (add 10 (c53 h) (add 5 (c21 h) (add 2 (c188 h st hn) (add 1 (c146 h) (add 9 (c149 h) (add 0 (c145 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c190 : Cut (flags t) 2199023255556 8589934592 := propagate (add 3 (c172 h st) (add 27 (c187 h st hn) (add 25 (c80 h) (add 34 (c174 h st) (add 18 (c189 h st hn) (add 20 (c94 h) (add 26 (c54 h) (add 17 (c77 h) (add 10 (c7 h) (add 13 (c53 h) (add 6 (c26 h) (add 4 (c78 h) (add 11 (c14 h) (add 19 (c150 h) (add 9 (c157 h) (add 1 (c154 h) (add 0 (c153 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c191 : Cut (flags t) 2199158262848 25871659572 := propagate (add 3 (c172 h st) (add 1 (c152 hn) (add 0 (c151 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c192 : Cut (flags t) 2199158262848 25871659060 := propagate (add 9 (c191 h st hn) (add 1 (c155 h) (add 0 (c156 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c193 : Cut (flags t) 2199023255552 8589934592 := propagate (add 3 (c172 h st) (add 34 (c174 h st) (add 27 (c187 h st hn) (add 26 (c54 h) (add 25 (c80 h) (add 18 (c189 h st hn) (add 20 (c94 h) (add 17 (c77 h) (add 10 (c7 h) (add 19 (c150 h) (add 13 (c53 h) (add 12 (c23 h) (add 6 (c26 h) (add 5 (c58 h) (add 4 (c78 h) (add 11 (c14 h) (add 2 (c190 h st hn) (add 0 (c192 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c194 : Cut (flags t) 2199023255552 0 := propagate (add 3 (c172 h st) (add 34 (c174 h st) (add 33 (c193 h st hn) (add 26 (c24 h) (add 25 (c162 h) (add 27 (c163 h) (add 10 (c10 h) (add 17 (c11 h) (add 6 (c181 h st) (add 5 (c58 h) (add 4 (c160 h) (add 11 (c61 h st) (add 18 (c62 h st) (add 20 (c6 h) (add 2 (c4 h) (add 9 (c43 h) (add 13 (c34 h) (add 12 (c59 h) (add 19 (c161 h) (add 1 (c159 h) (add 0 (c158 hn) (nil (flags t))))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c195 : Cut (flags t) 8590208064 134217728 := propagate (add 3 (c172 h st) (add 41 (c194 h st hn) (add 25 (c50 h) (add 34 (c56 h) (add 12 (c64 h) (add 9 (c86 h) (add 1 (c159 h) (add 20 (c38 h) (add 17 (c6 h) (add 2 (c5 h) (add 4 (c71 h) (add 26 (c11 h) (add 5 (c98 h) (add 19 (c75 h) (add 0 (c103 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c196 : Cut (flags t) 262224 134217728 := propagate (add 41 (c194 h st hn) (add 34 (c18 h) (add 20 (c71 h) (add 0 (c38 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c197 : Cut (flags t) 8590206016 134217728 := propagate (add 3 (c172 h st) (add 4 (c196 h st hn) (add 11 (c195 h st hn) (add 0 (c61 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c198 : Cut (flags t) 8590196736 167773184 := propagate (add 3 (c172 h st) (add 41 (c194 h st hn) (add 26 (c10 h) (add 17 (c8 h) (add 34 (c122 h) (add 20 (c6 h) (add 0 (c38 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c199 : Cut (flags t) 33816576 134217728 := propagate (add 41 (c194 h st hn) (add 34 (c19 h) (add 20 (c76 h) (add 0 (c38 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c200 : Cut (flags t) 8590197824 134217728 := propagate (add 41 (c194 h st hn) (add 13 (c197 h st hn) (add 20 (c35 h) (add 34 (c37 h) (add 0 (c40 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c201 : Cut (flags t) 8590197760 134217728 := propagate (add 41 (c194 h st hn) (add 6 (c200 h st hn) (add 20 (c31 h) (add 34 (c33 h) (add 0 (c48 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c202 : Cut (flags t) 8590196736 167772160 := propagate (add 10 (c198 h st hn) (add 0 (c201 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c203 : Cut (flags t) 8590196736 134217728 := propagate (add 25 (c199 h st hn) (add 0 (c202 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c204 : Cut (flags t) 25769804800 167772160 := propagate (add 41 (c194 h st hn) (add 3 (c172 h st) (add 26 (c122 h) (add 17 (c11 h) (add 20 (c116 h) (add 6 (c31 h) (add 13 (c35 h) (add 4 (c55 h) (add 11 (c56 h) (add 0 (c61 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c205 : Cut (flags t) 8591125568 262144 := propagate (add 3 (c172 h st) (add 41 (c194 h st hn) (add 4 (c62 h st) (add 5 (c95 h) (add 19 (c97 h) (add 0 (c99 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c206 : Cut (flags t) 8589935616 167772160 := propagate (add 3 (c172 h st) (add 41 (c194 h st hn) (add 18 (c203 h st hn) (add 34 (c204 h st hn) (add 13 (c37 h) (add 6 (c33 h) (add 20 (c38 h) (add 2 (c45 h) (add 9 (c46 h) (add 1 (c101 h) (add 11 (c96 h) (add 12 (c64 h) (add 17 (c205 h st hn) (add 26 (c11 h) (add 19 (c2 h) (add 5 (c105 h) (add 4 (c98 h) (add 0 (c104 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c207 : Cut (flags t) 8658233424 0 := propagate (add 41 (c194 h st hn) (add 5 (c95 h) (add 19 (c106 h) (add 0 (c99 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c208 : Cut (flags t) 8589934592 167772160 := propagate (add 3 (c172 h st) (add 41 (c194 h st hn) (add 18 (c203 h st hn) (add 10 (c206 h st hn) (add 26 (c10 h) (add 17 (c8 h) (add 34 (c122 h) (add 13 (c37 h) (add 6 (c33 h) (add 20 (c38 h) (add 1 (c133 h) (add 2 (c45 h) (add 9 (c46 h) (add 11 (c96 h) (add 4 (c207 h st hn) (add 5 (c98 h) (add 12 (c102 h) (add 19 (c107 h) (add 0 (c100 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c209 : Cut (flags t) 8589934592 134217728 := propagate (add 3 (c172 h st) (add 41 (c194 h st hn) (add 18 (c203 h st hn) (add 25 (c208 h st hn) (add 34 (c20 h) (add 26 (c52 h) (add 13 (c37 h) (add 20 (c38 h) (add 11 (c96 h) (add 17 (c66 h) (add 10 (c50 h) (add 0 (c9 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c210 : Cut (flags t) 8724818016 17281848852 := propagate (add 41 (c194 h st hn) (add 3 (c172 h st) (add 1 (c111 hn) (add 0 (c112 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c211 : Cut (flags t) 8589934592 1024 := propagate (add 3 (c172 h st) (add 41 (c194 h st hn) (add 27 (c209 h st hn) (add 34 (c121 h) (add 26 (c115 h) (add 25 (c80 h) (add 17 (c7 h) (add 20 (c47 h) (add 18 (c77 h) (add 19 (c109 h) (add 6 (c32 h) (add 13 (c36 h) (add 5 (c110 h) (add 4 (c78 h) (add 2 (c108 h) (add 11 (c13 h) (add 12 (c114 h) (add 9 (c113 h) (add 0 (c210 h st hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c212 : Cut (flags t) 8589934592 0 := propagate (add 41 (c194 h st hn) (add 27 (c209 h st hn) (add 34 (c121 h) (add 10 (c211 h st hn) (add 13 (c53 h) (add 6 (c29 h) (add 20 (c36 h) (add 0 (c39 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c213 : Cut (flags t) 134217728 8192 := propagate (add 41 (c194 h st hn) (add 34 (c121 h) (add 6 (c29 h) (add 20 (c36 h) (add 0 (c39 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c214 : Cut (flags t) 202385460 17214342722 := propagate (add 41 (c194 h st hn) (add 33 (c212 h st hn) (add 3 (c172 h st) (add 12 (c90 hn) (add 0 (c93 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c215 : Cut (flags t) 135266304 0 := propagate (add 33 (c212 h st hn) (add 3 (c172 h st) (add 13 (c213 h st hn) (add 10 (c53 h) (add 34 (c121 h) (add 25 (c80 h) (add 6 (c39 h) (add 17 (c47 h) (add 18 (c94 h) (add 9 (c46 h) (add 11 (c96 h) (add 19 (c73 h) (add 26 (c7 h) (add 4 (c15 h) (add 2 (c2 h) (add 5 (c92 h) (add 1 (c91 h) (add 0 (c214 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c216 : Cut (flags t) 134217732 0 := propagate (add 3 (c172 h st) (add 33 (c212 h st hn) (add 41 (c194 h st hn) (add 25 (c80 h) (add 34 (c121 h) (add 20 (c215 h st hn) (add 6 (c32 h) (add 4 (c78 h) (add 13 (c213 h st hn) (add 10 (c53 h) (add 18 (c15 h) (add 17 (c77 h) (add 26 (c7 h) (add 5 (c85 h) (add 19 (c81 h) (add 11 (c14 h) (add 9 (c86 h) (add 12 (c89 h) (add 1 (c83 h) (add 0 (c84 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c217 : Cut (flags t) 202123328 17214604854 := propagate (add 41 (c194 h st hn) (add 33 (c212 h st hn) (add 3 (c172 h st) (add 12 (c82 hn) (add 0 (c87 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c218 : Cut (flags t) 202123328 17214604852 := propagate (add 41 (c194 h st hn) (add 1 (c217 h st hn) (add 12 (c83 h) (add 0 (c88 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c219 : Cut (flags t) 134217728 0 := propagate (add 41 (c194 h st hn) (add 3 (c172 h st) (add 33 (c212 h st hn) (add 25 (c80 h) (add 34 (c121 h) (add 13 (c213 h st hn) (add 10 (c53 h) (add 20 (c215 h st hn) (add 6 (c32 h) (add 4 (c78 h) (add 11 (c14 h) (add 18 (c15 h) (add 9 (c86 h) (add 17 (c77 h) (add 26 (c7 h) (add 19 (c81 h) (add 5 (c85 h) (add 2 (c216 h st hn) (add 0 (c218 h st hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c220 : Cut (flags t) 0 17180001280 := propagate (add 41 (c194 h st hn) (add 3 (c172 h st) (add 27 (c219 h st hn) (add 33 (c212 h st hn) (add 13 (c37 h) (add 20 (c38 h) (add 9 (c46 h) (add 6 (c33 h) (add 2 (c45 h) (add 25 (c8 h) (add 18 (c76 h) (add 19 (c73 h) (add 0 (c2 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c221 : Cut (flags t) 68298864 17214211590 := propagate (add 41 (c194 h st hn) (add 33 (c212 h st hn) (add 27 (c219 h st hn) (add 3 (c172 h st) (add 12 (c67 hn) (add 0 (c70 hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c222 : Cut (flags t) 68296816 17214211590 := propagate (add 33 (c212 h st hn) (add 11 (c221 h st hn) (add 0 (c16 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c223 : Cut (flags t) 0 17179870208 := propagate (add 3 (c172 h st) (add 27 (c219 h st hn) (add 33 (c212 h st hn) (add 41 (c194 h st hn) (add 13 (c37 h) (add 6 (c33 h) (add 20 (c38 h) (add 1 (c133 h) (add 2 (c45 h) (add 9 (c46 h) (add 17 (c220 h st hn) (add 25 (c66 h) (add 18 (c6 h) (add 26 (c10 h) (add 4 (c15 h) (add 19 (c73 h) (add 5 (c69 h) (add 0 (c222 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c224 : Cut (flags t) 0 1024 := propagate (add 3 (c172 h st) (add 27 (c219 h st hn) (add 41 (c194 h st hn) (add 33 (c212 h st hn) (add 34 (c223 h st hn) (add 25 (c170 h) (add 17 (c8 h) (add 20 (c116 h) (add 18 (c165 h) (add 6 (c31 h) (add 13 (c35 h) (add 4 (c55 h) (add 11 (c56 h) (add 0 (c12 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c225 : Cut (flags t) 17179869184 1048576 := propagate (add 27 (c219 h st hn) (add 41 (c194 h st hn) (add 10 (c224 h st hn) (add 3 (c172 h st) (add 6 (c31 h) (add 13 (c35 h) (add 4 (c55 h) (add 11 (c56 h) (add 0 (c61 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c226 : Cut (flags t) 17179869184 0 := propagate (add 3 (c172 h st) (add 27 (c219 h st hn) (add 33 (c212 h st hn) (add 41 (c194 h st hn) (add 10 (c224 h st hn) (add 25 (c170 h) (add 20 (c225 h st hn) (add 6 (c40 h) (add 18 (c48 h) (add 17 (c116 h) (add 13 (c28 h) (add 26 (c11 h) (add 11 (c56 h) (add 9 (c46 h) (add 4 (c61 h st) (add 2 (c117 h) (add 1 (c119 h) (add 19 (c2 h) (add 5 (c118 h) (add 12 (c44 h) (add 0 (c120 hn) (nil (flags t))))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c227 : Cut (flags t) 0 8192 := propagate (add 34 (c226 h st hn) (add 41 (c194 h st hn) (add 27 (c219 h st hn) (add 0 (c37 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c228 : Cut (flags t) 0 64 := propagate (add 34 (c226 h st hn) (add 41 (c194 h st hn) (add 27 (c219 h st hn) (add 0 (c33 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c229 : Cut (flags t) 0 1048576 := propagate (add 34 (c226 h st hn) (add 41 (c194 h st hn) (add 27 (c219 h st hn) (add 0 (c38 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c230 : Cut (flags t) 512 0 := propagate (add 13 (c227 h st hn) (add 20 (c229 h st hn) (add 0 (c46 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c231 : Cut (flags t) 4 0 := propagate (add 20 (c229 h st hn) (add 6 (c228 h st hn) (add 0 (c45 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c232 : Cut (flags t) 2 0 := propagate (add 20 (c229 h st hn) (add 6 (c228 h st hn) (add 13 (c227 h st hn) (add 0 (c101 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c233 : Cut (flags t) 16 0 := propagate (add 34 (c226 h st hn) (add 2 (c231 h st hn) (add 9 (c230 h st hn) (add 33 (c212 h st hn) (add 41 (c194 h st hn) (add 20 (c229 h st hn) (add 13 (c227 h st hn) (add 10 (c224 h st hn) (add 6 (c228 h st hn) (add 25 (c65 h) (add 18 (c71 h) (add 5 (c69 h) (add 11 (c16 h) (add 19 (c73 h) (add 12 (c64 h) (add 17 (c2 h) (add 26 (c22 h) (add 0 (c68 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c234 : Cut (flags t) 0 2048 := propagate (add 4 (c233 h st hn) (add 3 (c172 h st) (add 10 (c224 h st hn) (add 0 (c61 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c235 : Cut (flags t) 33554432 0 := propagate (add 11 (c234 h st hn) (add 10 (c224 h st hn) (add 0 (c50 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c236 : Cut (flags t) 4096 0 := propagate (add 11 (c234 h st hn) (add 10 (c224 h st hn) (add 13 (c227 h st hn) (add 0 (c64 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c237 : Cut (flags t) 0 262144 := propagate (add 25 (c235 h st hn) (add 34 (c226 h st hn) (add 33 (c212 h st hn) (add 4 (c233 h st hn) (add 0 (c15 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c238 : Cut (flags t) 0 524288 := propagate (add 18 (c237 h st hn) (add 41 (c194 h st hn) (add 33 (c212 h st hn) (add 20 (c229 h st hn) (add 0 (c72 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c239 : Cut (flags t) 131072 0 := propagate (add 18 (c237 h st hn) (add 20 (c229 h st hn) (add 0 (c6 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c240 : Cut (flags t) 0 67108864 := propagate (add 17 (c239 h st hn) (add 27 (c219 h st hn) (add 25 (c235 h st hn) (add 3 (c172 h st) (add 0 (c11 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c241 : Cut (flags t) 0 32 := propagate (add 26 (c240 h st hn) (add 10 (c224 h st hn) (add 11 (c234 h st hn) (add 18 (c237 h st hn) (add 6 (c228 h st hn) (add 13 (c227 h st hn) (add 20 (c229 h st hn) (add 41 (c194 h st hn) (add 34 (c226 h st hn) (add 33 (c212 h st hn) (add 27 (c219 h st hn) (add 25 (c235 h st hn) (add 17 (c239 h st hn) (add 19 (c238 h st hn) (add 1 (c232 h st hn) (add 9 (c230 h st hn) (add 12 (c236 h st hn) (add 4 (c233 h st hn) (add 3 (c172 h st) (add 2 (c231 h st hn) (add 0 (c74 hn) (nil (flags t))))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c242 : Cut (flags t) 0 0 := propagate (add 5 (c241 h st hn) (add 26 (c240 h st hn) (add 6 (c228 h st hn) (add 10 (c224 h st hn) (add 11 (c234 h st hn) (add 18 (c237 h st hn) (add 13 (c227 h st hn) (add 20 (c229 h st hn) (add 19 (c238 h st hn) (add 0 (c75 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
theorem cover : Canon 17 t := by
  by_contra hn
  exact c242 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K17
