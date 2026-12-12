module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K9
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 9 t) (st : Stable 9 t) (hn : ¬ Canon 9 t)
include h in
private theorem c0 : Cut (flags t) 74 0 := h.colCut 0 0 (by decide +kernel)
include h in
private theorem c1 : Cut (flags t) 9218 0 := h.colCut 1 0 (by decide +kernel)
include h in
private theorem c2 : Cut (flags t) 0 100795400 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c3 : Cut (flags t) 0 167904264 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c4 : Cut (flags t) 0 201458696 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c5 : Cut (flags t) 0 234882056 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c6 : Cut (flags t) 0 235012104 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c7 : Cut (flags t) 0 235013120 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c8 : Cut (flags t) 134218760 0 := h.colCut 3 0 (by decide +kernel)
include h in
private theorem c9 : Cut (flags t) 234881024 0 := h.colCut 3 2 (by decide +kernel)
include h in
private theorem c10 : Cut (flags t) 0 8623753232 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c11 : Cut (flags t) 0 25770067984 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c12 : Cut (flags t) 0 25803620368 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c13 : Cut (flags t) 0 25803622400 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 0 8657571872 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 0 2199090892832 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 0 2207613718560 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 0 2207680303136 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 0 2207680823328 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 0 2207680827392 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 0 17180926016 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 0 2199024312384 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 0 17314095168 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 0 2199157481536 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 0 2216203132992 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 0 17315135552 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 0 2199158521920 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 0 2216204173376 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 0 2216337342528 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 0 17315143680 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c30 : Cut (flags t) 0 2199158530048 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c31 : Cut (flags t) 0 2216204181504 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c32 : Cut (flags t) 0 2216337350656 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 0 2216338391040 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c34 : Cut (flags t) 134225984 0 := h.colCut 6 0 (by decide +kernel)
include h in
private theorem c35 : Cut (flags t) 4646 0 := h.pairCut 0 1 (by decide +kernel)
include h in
private theorem c36 : Cut (flags t) 6194 0 := h.pairCut 0 1 (by decide +kernel)
include h in
private theorem c37 : Cut (flags t) 67245568 0 := h.pairCut 1 3 (by decide +kernel)
include h in
private theorem c38 : Cut (flags t) 17181182464 0 := h.pairCut 2 4 (by decide +kernel)
include h in
private theorem c39 : Cut (flags t) 528932 0 := h.pairCut 2 5 (by decide +kernel)
include h in
private theorem c40 : Cut (flags t) 17214612480 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c41 : Cut (flags t) 134217800 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c42 : Cut (flags t) 134226944 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c43 : Cut (flags t) 135397376 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c44 : Cut (flags t) 17347641344 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c45 : Cut (flags t) 2199224582144 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c46 : Cut (flags t) 100669488 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c47 : Cut (flags t) 8589934640 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c48 : Cut (flags t) 8589940736 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c49 : Cut (flags t) 8690597888 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c50 : Cut (flags t) 1321040 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c51 : Cut (flags t) 17179869264 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c52 : Cut (flags t) 17179879424 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c53 : Cut (flags t) 17181179904 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c54 : Cut (flags t) 1585248 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c55 : Cut (flags t) 202899552 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c56 : Cut (flags t) 202911744 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c57 : Cut (flags t) 2199023255648 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c58 : Cut (flags t) 2199023267840 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c59 : Cut (flags t) 2199024828416 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c60 : Cut (flags t) 16 32 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c61 : Cut (flags t) 2096 4096 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c62 : Cut (flags t) 2048 4144 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c63 : Cut (flags t) 262192 530432 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c64 : Cut (flags t) 268288 524336 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c65 : Cut (flags t) 268336 524288 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c66 : Cut (flags t) 262144 530480 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c67 : Cut (flags t) 33560624 67895296 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c68 : Cut (flags t) 33560576 67895344 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c69 : Cut (flags t) 33554480 67901440 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c70 : Cut (flags t) 17179875376 2199124705280 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c71 : Cut (flags t) 4 512 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c72 : Cut (flags t) 8 1536 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c73 : Cut (flags t) 12 1024 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c74 : Cut (flags t) 16 3584 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c75 : Cut (flags t) 20 3072 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c76 : Cut (flags t) 36 7168 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c77 : Cut (flags t) 112 9728 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c78 : Cut (flags t) 116 9216 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c79 : Cut (flags t) 96 13824 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c80 : Cut (flags t) 100 13312 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c81 : Cut (flags t) 272480 529948 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c82 : Cut (flags t) 33564768 67900956 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h in
private theorem c83 : Cut (flags t) 1454712 0 := h.totalCut (by decide +kernel)
include h in
private theorem c84 : Cut (flags t) 9216 17213425664 := h.momentCut {1,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c85 : Cut (flags t) 15360 0 := h.momentCut {3,4,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c86 : Cut (flags t) 34616432 2224995305998 := reject hn (by decide +kernel)
include h in
private theorem c87 : Cut (flags t) 34616944 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c88 : Cut (flags t) 1057280 17180133376 := h.momentCut {1,2,6} {0} (1) (by decide +kernel)
include h in
private theorem c89 : Cut (flags t) 34747504 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c90 : Cut (flags t) 34748512 2224995173918 := reject hn (by decide +kernel)
include h in
private theorem c91 : Cut (flags t) 14848 0 := h.momentCut {2,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c92 : Cut (flags t) 8256 17179871248 := h.momentCut {0,1,6} {0} (1) (by decide +kernel)
include hn in
private theorem c93 : Cut (flags t) 34878576 2224995043854 := reject hn (by decide +kernel)
include h in
private theorem c94 : Cut (flags t) 34996224 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c95 : Cut (flags t) 1572864 201457664 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c96 : Cut (flags t) 9216 2199090368512 := h.momentCut {1,3,6} {0} (1) (by decide +kernel)
include hn in
private theorem c97 : Cut (flags t) 35268704 2224994653726 := reject hn (by decide +kernel)
include h in
private theorem c98 : Cut (flags t) 8258 0 := h.momentCut {0,1,6} {0} (1) (by decide +kernel)
include hn in
private theorem c99 : Cut (flags t) 35269216 2224994653214 := reject hn (by decide +kernel)
include h in
private theorem c100 : Cut (flags t) 35269224 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c101 : Cut (flags t) 35272768 2224994649662 := reject hn (by decide +kernel)
include hn in
private theorem c102 : Cut (flags t) 68302960 2224961619470 := reject hn (by decide +kernel)
include h in
private theorem c103 : Cut (flags t) 67108968 0 := h.momentCut {0,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c104 : Cut (flags t) 1310720 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include hn in
private theorem c105 : Cut (flags t) 68562016 2224961360414 := reject hn (by decide +kernel)
include h in
private theorem c106 : Cut (flags t) 68563568 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c107 : Cut (flags t) 68565088 2224961357342 := reject hn (by decide +kernel)
include h in
private theorem c108 : Cut (flags t) 100663296 917504 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c109 : Cut (flags t) 101852272 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c110 : Cut (flags t) 101853280 2224928069150 := reject hn (by decide +kernel)
include h in
private theorem c111 : Cut (flags t) 1057280 2199023783936 := h.momentCut {1,2,6} {0} (1) (by decide +kernel)
include h in
private theorem c112 : Cut (flags t) 100663296 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c113 : Cut (flags t) 101857376 2224928065054 := reject hn (by decide +kernel)
include h in
private theorem c114 : Cut (flags t) 33565696 0 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c115 : Cut (flags t) 101986928 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c116 : Cut (flags t) 101988448 2224927933982 := reject hn (by decide +kernel)
include hn in
private theorem c117 : Cut (flags t) 102245488 2224927676942 := reject hn (by decide +kernel)
include hn in
private theorem c118 : Cut (flags t) 102246496 2224927675934 := reject hn (by decide +kernel)
include h in
private theorem c119 : Cut (flags t) 1057280 134349824 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c120 : Cut (flags t) 68812800 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c121 : Cut (flags t) 135273584 2224894648846 := reject hn (by decide +kernel)
include h in
private theorem c122 : Cut (flags t) 135274096 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c123 : Cut (flags t) 134218752 17213425664 := h.momentCut {1,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c124 : Cut (flags t) 134217792 17213423632 := h.momentCut {0,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c125 : Cut (flags t) 134225920 17213425664 := h.momentCut {1,3,6} {0} (1) (by decide +kernel)
include hn in
private theorem c126 : Cut (flags t) 135797872 2224894124558 := reject hn (by decide +kernel)
include h in
private theorem c127 : Cut (flags t) 167772160 11264 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include hn in
private theorem c128 : Cut (flags t) 168825968 2224861096462 := reject hn (by decide +kernel)
include h in
private theorem c129 : Cut (flags t) 135271538 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c130 : Cut (flags t) 168826480 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c131 : Cut (flags t) 168826976 2224861095454 := reject hn (by decide +kernel)
include h in
private theorem c132 : Cut (flags t) 4130 524804 := h.momentCut {0,1,5} {0} (1) (by decide +kernel)
include hn in
private theorem c133 : Cut (flags t) 168827488 2224861094942 := reject hn (by decide +kernel)
include h in
private theorem c134 : Cut (flags t) 168827490 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c135 : Cut (flags t) 1048644 17180131344 := h.momentCut {0,2,6} {0} (1) (by decide +kernel)
include h in
private theorem c136 : Cut (flags t) 167775232 0 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c137 : Cut (flags t) 167772160 88 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c138 : Cut (flags t) 169082880 2207680823296 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c139 : Cut (flags t) 134218752 2199090368512 := h.momentCut {1,3,6} {0} (1) (by decide +kernel)
include hn in
private theorem c140 : Cut (flags t) 169347680 2224860574750 := reject hn (by decide +kernel)
include hn in
private theorem c141 : Cut (flags t) 169347682 2224860574748 := reject hn (by decide +kernel)
include hn in
private theorem c142 : Cut (flags t) 169350256 2224860572174 := reject hn (by decide +kernel)
include h in
private theorem c143 : Cut (flags t) 134217792 2199090364448 := h.momentCut {0,3,6} {0} (1) (by decide +kernel)
include hn in
private theorem c144 : Cut (flags t) 169351264 2224860571166 := reject hn (by decide +kernel)
include hn in
private theorem c145 : Cut (flags t) 169351266 2224860571164 := reject hn (by decide +kernel)
include h in
private theorem c146 : Cut (flags t) 528896 67240960 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c147 : Cut (flags t) 134225920 2199090368512 := h.momentCut {1,3,6} {0} (1) (by decide +kernel)
include hn in
private theorem c148 : Cut (flags t) 169359408 2224860563022 := reject hn (by decide +kernel)
include hn in
private theorem c149 : Cut (flags t) 202381936 2224827540494 := reject hn (by decide +kernel)
include h in
private theorem c150 : Cut (flags t) 202382448 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c151 : Cut (flags t) 202389552 2224827532878 := reject hn (by decide +kernel)
include hn in
private theorem c152 : Cut (flags t) 202642032 2224827280398 := reject hn (by decide +kernel)
include h in
private theorem c153 : Cut (flags t) 202642034 0 := h.totalCut (by decide +kernel)
include h in
private theorem c154 : Cut (flags t) 1310720 84 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c155 : Cut (flags t) 8657043456 917504 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c156 : Cut (flags t) 8658233440 2216371688990 := reject hn (by decide +kernel)
include hn in
private theorem c157 : Cut (flags t) 8658234464 2216371687966 := reject hn (by decide +kernel)
include h in
private theorem c158 : Cut (flags t) 8658496608 0 := h.totalCut (by decide +kernel)
include h in
private theorem c159 : Cut (flags t) 8590458880 0 := h.momentCut {2,4,5} {1} (1) (by decide +kernel)
include h in
private theorem c160 : Cut (flags t) 8757706752 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c161 : Cut (flags t) 1032 0 := h.momentCut {0,1,3} {0} (1) (by decide +kernel)
include hn in
private theorem c162 : Cut (flags t) 17180275304 2207849647126 := reject hn (by decide +kernel)
include h in
private theorem c163 : Cut (flags t) 8256 1049092 := h.momentCut {0,1,6} {0} (1) (by decide +kernel)
include hn in
private theorem c164 : Cut (flags t) 17180276320 2207849646110 := reject hn (by decide +kernel)
include h in
private theorem c165 : Cut (flags t) 17180276324 0 := h.totalCut (by decide +kernel)
include h in
private theorem c166 : Cut (flags t) 786432 0 := h.momentCut {2,4,5} {1} (1) (by decide +kernel)
include hn in
private theorem c167 : Cut (flags t) 17181055592 2207848866838 := reject hn (by decide +kernel)
include hn in
private theorem c168 : Cut (flags t) 17181056096 2207848866334 := reject hn (by decide +kernel)
include hn in
private theorem c169 : Cut (flags t) 17181056608 2207848865822 := reject hn (by decide +kernel)
include h in
private theorem c170 : Cut (flags t) 17181056610 0 := h.totalCut (by decide +kernel)
include h in
private theorem c171 : Cut (flags t) 17181056612 0 := h.totalCut (by decide +kernel)
include h in
private theorem c172 : Cut (flags t) 1057280 70 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c173 : Cut (flags t) 17181061690 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c174 : Cut (flags t) 17181062192 2207848860238 := reject hn (by decide +kernel)
include h in
private theorem c175 : Cut (flags t) 17181062708 0 := h.totalCut (by decide +kernel)
include h in
private theorem c176 : Cut (flags t) 17181442048 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c177 : Cut (flags t) 17213423616 1441792 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include hn in
private theorem c178 : Cut (flags t) 17213567584 2207816354846 := reject hn (by decide +kernel)
include hn in
private theorem c179 : Cut (flags t) 17213567588 2207816354842 := reject hn (by decide +kernel)
include h in
private theorem c180 : Cut (flags t) 17213567592 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c181 : Cut (flags t) 17213568608 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c182 : Cut (flags t) 72 1179652 := h.momentCut {0,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c183 : Cut (flags t) 17213695488 2207680823296 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c184 : Cut (flags t) 17213816832 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c185 : Cut (flags t) 17214087776 2207815834654 := reject hn (by decide +kernel)
include hn in
private theorem c186 : Cut (flags t) 17214087784 2207815834646 := reject hn (by decide +kernel)
include h in
private theorem c187 : Cut (flags t) 528896 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include hn in
private theorem c188 : Cut (flags t) 17214091844 2207815830586 := reject hn (by decide +kernel)
include hn in
private theorem c189 : Cut (flags t) 17214091872 2207815830558 := reject hn (by decide +kernel)
include h in
private theorem c190 : Cut (flags t) 17214092868 0 := h.totalCut (by decide +kernel)
include h in
private theorem c191 : Cut (flags t) 17213423616 11264 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c192 : Cut (flags t) 17180917760 10752 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include hn in
private theorem c193 : Cut (flags t) 17214477920 2207815444510 := reject hn (by decide +kernel)
include h in
private theorem c194 : Cut (flags t) 17214477922 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c195 : Cut (flags t) 1048644 134348808 := h.momentCut {0,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c196 : Cut (flags t) 17214478952 2207815443478 := reject hn (by decide +kernel)
include h in
private theorem c197 : Cut (flags t) 17213426688 0 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c198 : Cut (flags t) 17213423616 88 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include hn in
private theorem c199 : Cut (flags t) 17214485552 2207815436878 := reject hn (by decide +kernel)
include hn in
private theorem c200 : Cut (flags t) 17214485600 2207815436830 := reject hn (by decide +kernel)
include h in
private theorem c201 : Cut (flags t) 17214486068 0 := h.totalCut (by decide +kernel)
include h in
private theorem c202 : Cut (flags t) 17214486112 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c203 : Cut (flags t) 17214603264 2207680823296 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c204 : Cut (flags t) 17180131328 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include hn in
private theorem c205 : Cut (flags t) 17247380064 2207782542366 := reject hn (by decide +kernel)
include hn in
private theorem c206 : Cut (flags t) 17247381088 2207782541342 := reject hn (by decide +kernel)
include h in
private theorem c207 : Cut (flags t) 17247381092 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c208 : Cut (flags t) 17247384128 2207782538302 := reject hn (by decide +kernel)
include hn in
private theorem c209 : Cut (flags t) 17247384132 2207782538298 := reject hn (by decide +kernel)
include hn in
private theorem c210 : Cut (flags t) 17247384136 2207782538294 := reject hn (by decide +kernel)
include hn in
private theorem c211 : Cut (flags t) 17247384160 2207782538270 := reject hn (by decide +kernel)
include h in
private theorem c212 : Cut (flags t) 17247384164 0 := h.totalCut (by decide +kernel)
include h in
private theorem c213 : Cut (flags t) 17180917760 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include hn in
private theorem c214 : Cut (flags t) 17248160352 2207781762078 := reject hn (by decide +kernel)
include hn in
private theorem c215 : Cut (flags t) 17248160354 2207781762076 := reject hn (by decide +kernel)
include hn in
private theorem c216 : Cut (flags t) 17248160864 2207781761566 := reject hn (by decide +kernel)
include h in
private theorem c217 : Cut (flags t) 17248160866 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c218 : Cut (flags t) 17248161376 2207781761054 := reject hn (by decide +kernel)
include h in
private theorem c219 : Cut (flags t) 17248161380 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c220 : Cut (flags t) 17248163904 2207781758526 := reject hn (by decide +kernel)
include hn in
private theorem c221 : Cut (flags t) 17248163906 2207781758524 := reject hn (by decide +kernel)
include hn in
private theorem c222 : Cut (flags t) 17248163936 2207781758494 := reject hn (by decide +kernel)
include hn in
private theorem c223 : Cut (flags t) 17248164416 2207781758014 := reject hn (by decide +kernel)
include hn in
private theorem c224 : Cut (flags t) 17248164418 2207781758012 := reject hn (by decide +kernel)
include h in
private theorem c225 : Cut (flags t) 1048644 2199023779872 := h.momentCut {0,2,6} {0} (1) (by decide +kernel)
include hn in
private theorem c226 : Cut (flags t) 17248164424 2207781758006 := reject hn (by decide +kernel)
include hn in
private theorem c227 : Cut (flags t) 17248164448 2207781757982 := reject hn (by decide +kernel)
include h in
private theorem c228 : Cut (flags t) 17248164450 0 := h.totalCut (by decide +kernel)
include h in
private theorem c229 : Cut (flags t) 17248164452 0 := h.totalCut (by decide +kernel)
include h in
private theorem c230 : Cut (flags t) 67113984 42 := h.momentCut {1,3,5} {2} (1) (by decide +kernel)
include h in
private theorem c231 : Cut (flags t) 17248164930 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c232 : Cut (flags t) 17248164960 2207781757470 := reject hn (by decide +kernel)
include hn in
private theorem c233 : Cut (flags t) 17248166960 2207781755470 := reject hn (by decide +kernel)
include h in
private theorem c234 : Cut (flags t) 17248170546 0 := h.totalCut (by decide +kernel)
include h in
private theorem c235 : Cut (flags t) 67122176 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c236 : Cut (flags t) 17280532480 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c237 : Cut (flags t) 17314086912 1441792 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include hn in
private theorem c238 : Cut (flags t) 17314224224 2207715698206 := reject hn (by decide +kernel)
include hn in
private theorem c239 : Cut (flags t) 17314224736 2207715697694 := reject hn (by decide +kernel)
include h in
private theorem c240 : Cut (flags t) 17314224738 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c241 : Cut (flags t) 17314224740 2207715697690 := reject hn (by decide +kernel)
include hn in
private theorem c242 : Cut (flags t) 17314225248 2207715697182 := reject hn (by decide +kernel)
include h in
private theorem c243 : Cut (flags t) 17314225760 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c244 : Cut (flags t) 17314230832 2207715691598 := reject hn (by decide +kernel)
include h in
private theorem c245 : Cut (flags t) 17314230834 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c246 : Cut (flags t) 17314230840 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c247 : Cut (flags t) 17180131328 10752 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c248 : Cut (flags t) 134217792 1179652 := h.momentCut {0,3,6} {0} (1) (by decide +kernel)
include hn in
private theorem c249 : Cut (flags t) 17314354788 2207715567642 := reject hn (by decide +kernel)
include h in
private theorem c250 : Cut (flags t) 17314356836 0 := h.totalCut (by decide +kernel)
include h in
private theorem c251 : Cut (flags t) 17180131328 84 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c252 : Cut (flags t) 134217736 1179652 := h.momentCut {0,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c253 : Cut (flags t) 17314086912 11264 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c254 : Cut (flags t) 17314480128 2207680823296 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c255 : Cut (flags t) 17314744928 2207715177502 := reject hn (by decide +kernel)
include hn in
private theorem c256 : Cut (flags t) 17314744930 2207715177500 := reject hn (by decide +kernel)
include hn in
private theorem c257 : Cut (flags t) 17314748512 2207715173918 := reject hn (by decide +kernel)
include h in
private theorem c258 : Cut (flags t) 66 1049092 := h.momentCut {0,1,6} {0} (1) (by decide +kernel)
include hn in
private theorem c259 : Cut (flags t) 17314749024 2207715173406 := reject hn (by decide +kernel)
include hn in
private theorem c260 : Cut (flags t) 17314749536 2207715172894 := reject hn (by decide +kernel)
include hn in
private theorem c261 : Cut (flags t) 17314755120 2207715167310 := reject hn (by decide +kernel)
include hn in
private theorem c262 : Cut (flags t) 17315141168 2207714781262 := reject hn (by decide +kernel)
include h in
private theorem c263 : Cut (flags t) 17315141170 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c264 : Cut (flags t) 17315141172 2207714781258 := reject hn (by decide +kernel)
include h in
private theorem c265 : Cut (flags t) 17180917760 84 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include hn in
private theorem c266 : Cut (flags t) 17315142752 2207714779678 := reject hn (by decide +kernel)
include h in
private theorem c267 : Cut (flags t) 17314086912 88 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c268 : Cut (flags t) 17315143264 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c269 : Cut (flags t) 17315148346 0 := h.totalCut (by decide +kernel)
include h in
private theorem c270 : Cut (flags t) 17381195776 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c271 : Cut (flags t) 25769803776 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include hn in
private theorem c272 : Cut (flags t) 2199057999904 25971922526 := reject hn (by decide +kernel)
include hn in
private theorem c273 : Cut (flags t) 2199057999906 25971922524 := reject hn (by decide +kernel)
include hn in
private theorem c274 : Cut (flags t) 2199058000418 25971922012 := reject hn (by decide +kernel)
include hn in
private theorem c275 : Cut (flags t) 2199058000420 25971922010 := reject hn (by decide +kernel)
include h in
private theorem c276 : Cut (flags t) 2199058000422 0 := h.totalCut (by decide +kernel)
include h in
private theorem c277 : Cut (flags t) 2199058000426 0 := h.totalCut (by decide +kernel)
include h in
private theorem c278 : Cut (flags t) 2199024566272 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c279 : Cut (flags t) 2199123918848 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c280 : Cut (flags t) 2199157876768 25872045662 := reject hn (by decide +kernel)
include h in
private theorem c281 : Cut (flags t) 8194 1049092 := h.momentCut {0,1,6} {0} (1) (by decide +kernel)
include h in
private theorem c282 : Cut (flags t) 264704 22 := h.momentCut {1,2,4} {1} (1) (by decide +kernel)
include hn in
private theorem c283 : Cut (flags t) 2199157877282 25872045148 := reject hn (by decide +kernel)
include hn in
private theorem c284 : Cut (flags t) 2199157877284 25872045146 := reject hn (by decide +kernel)
include h in
private theorem c285 : Cut (flags t) 2199157877286 0 := h.totalCut (by decide +kernel)
include h in
private theorem c286 : Cut (flags t) 2199157877290 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c287 : Cut (flags t) 2199158528568 25871393862 := reject hn (by decide +kernel)
include hn in
private theorem c288 : Cut (flags t) 2199158529072 25871393358 := reject hn (by decide +kernel)
include h in
private theorem c289 : Cut (flags t) 2199158527488 25803620352 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c290 : Cut (flags t) 2199191027712 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c291 : Cut (flags t) 2207613190144 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include h in
private theorem c292 : Cut (flags t) 2216203124736 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include h st hn in
private theorem c293 : Cut (flags t) 2199158522880 0 := propagate (add 25 (c290 h) (add 33 (c291 h) (add 34 (c292 h) (add 18 (c278 h) (add 4 (c12 h) (add 5 (c60 h st) (add 11 (c13 h) (add 12 (c61 h st) (add 13 (c58 h) (add 1 (c36 h) (add 6 (c57 h) (add 17 (c43 h) (add 19 (c59 h) (add 26 (c45 h) (add 3 (c8 h) (add 9 (c289 h) (add 2 (c71 h st) (add 0 (c288 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c294 : Cut (flags t) 2199158528056 25871393862 := propagate (add 9 (c287 hn) (add 0 (c72 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c295 : Cut (flags t) 2199158521856 0 := propagate (add 25 (c290 h) (add 26 (c45 h) (add 34 (c292 h) (add 33 (c291 h) (add 19 (c59 h) (add 18 (c278 h) (add 17 (c43 h) (add 4 (c12 h) (add 11 (c13 h) (add 5 (c60 h st) (add 12 (c61 h st) (add 6 (c57 h) (add 1 (c36 h) (add 13 (c58 h) (add 10 (c293 h st hn) (add 3 (c2 h) (add 2 (c73 h st) (add 0 (c294 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c296 : Cut (flags t) 2199157473280 262144 := propagate (add 20 (c295 h st hn) (add 25 (c290 h) (add 34 (c292 h) (add 33 (c291 h) (add 4 (c12 h) (add 11 (c13 h) (add 5 (c60 h st) (add 12 (c61 h st) (add 6 (c57 h) (add 13 (c58 h) (add 0 (c20 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c297 : Cut (flags t) 2199157473344 0 := propagate (add 25 (c290 h) (add 34 (c292 h) (add 5 (c57 h) (add 4 (c124 h) (add 0 (c60 h st) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c298 : Cut (flags t) 134217728 101843968 := propagate (add 3 (c2 h) (add 2 (c73 h st) (add 0 (c252 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c299 : Cut (flags t) 2199157473320 0 := propagate (add 20 (c295 h st hn) (add 34 (c292 h) (add 6 (c297 h st) (add 13 (c20 h) (add 12 (c58 h) (add 25 (c290 h) (add 11 (c125 h) (add 4 (c61 h st) (add 26 (c45 h) (add 10 (c42 h) (add 17 (c298 h st) (add 18 (c296 h st hn) (add 2 (c73 h st) (add 9 (c72 h st) (add 1 (c282 h) (add 0 (c286 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c300 : Cut (flags t) 2199157473282 524292 := propagate (add 26 (c45 h) (add 33 (c291 h) (add 20 (c295 h st hn) (add 34 (c292 h) (add 6 (c297 h st) (add 13 (c20 h) (add 12 (c58 h) (add 5 (c14 h) (add 3 (c299 h st hn) (add 25 (c290 h) (add 11 (c125 h) (add 4 (c61 h st) (add 10 (c42 h) (add 17 (c298 h st) (add 18 (c296 h st hn) (add 9 (c281 h) (add 0 (c283 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h hn in
private theorem c301 : Cut (flags t) 2199157876768 25872045150 := propagate (add 9 (c280 hn) (add 0 (c282 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c302 : Cut (flags t) 2199157473280 524292 := propagate (add 26 (c45 h) (add 33 (c291 h) (add 20 (c295 h st hn) (add 34 (c292 h) (add 6 (c297 h st) (add 13 (c20 h) (add 12 (c58 h) (add 5 (c14 h) (add 3 (c299 h st hn) (add 25 (c290 h) (add 11 (c125 h) (add 4 (c61 h st) (add 10 (c42 h) (add 17 (c298 h st) (add 18 (c296 h st hn) (add 1 (c300 h st hn) (add 0 (c301 h hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h hn in
private theorem c303 : Cut (flags t) 2199157877284 25872045144 := propagate (add 1 (c284 hn) (add 0 (c285 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c304 : Cut (flags t) 2199157473280 524288 := propagate (add 26 (c45 h) (add 25 (c290 h) (add 20 (c295 h st hn) (add 34 (c292 h) (add 6 (c297 h st) (add 13 (c20 h) (add 10 (c42 h) (add 17 (c298 h st) (add 11 (c125 h) (add 12 (c58 h) (add 18 (c296 h st hn) (add 33 (c291 h) (add 5 (c14 h) (add 4 (c61 h st) (add 3 (c299 h st hn) (add 2 (c302 h st hn) (add 9 (c71 h st) (add 0 (c303 h hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c305 : Cut (flags t) 2199157473280 0 := propagate (add 18 (c296 h st hn) (add 19 (c304 h st hn) (add 0 (c166 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c306 : Cut (flags t) 2199023517696 0 := propagate (add 27 (c305 h st hn) (add 34 (c292 h) (add 19 (c166 h) (add 20 (c278 h) (add 6 (c25 h) (add 13 (c29 h) (add 5 (c57 h) (add 12 (c58 h) (add 4 (c60 h st) (add 11 (c62 h st) (add 0 (c66 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c307 : Cut (flags t) 2199023255552 4128 := propagate (add 18 (c306 h st hn) (add 34 (c292 h) (add 33 (c291 h) (add 4 (c60 h st) (add 11 (c62 h st) (add 0 (c11 h) (nil (flags t)))))))) (by decide +kernel)
include h hn in
private theorem c308 : Cut (flags t) 2199058000420 25971922008 := propagate (add 1 (c275 hn) (add 0 (c276 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c309 : Cut (flags t) 2199023394820 524312 := propagate (add 18 (c306 h st hn) (add 33 (c291 h) (add 34 (c292 h) (add 25 (c12 h) (add 11 (c11 h) (add 10 (c114 h) (add 26 (c279 h) (add 27 (c305 h st hn) (add 12 (c58 h) (add 5 (c307 h st hn) (add 6 (c57 h) (add 20 (c25 h) (add 9 (c71 h st) (add 0 (c308 h hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c310 : Cut (flags t) 2199023395328 524312 := propagate (add 2 (c309 h st hn) (add 18 (c306 h st hn) (add 33 (c291 h) (add 34 (c292 h) (add 25 (c12 h) (add 11 (c11 h) (add 10 (c114 h) (add 26 (c279 h) (add 27 (c305 h st hn) (add 12 (c58 h) (add 5 (c307 h st hn) (add 6 (c57 h) (add 20 (c25 h) (add 1 (c172 h) (add 0 (c274 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include hn in
private theorem c311 : Cut (flags t) 2199057999904 25971922524 := propagate (add 1 (c272 hn) (add 0 (c273 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c312 : Cut (flags t) 2199023394816 524312 := propagate (add 18 (c306 h st hn) (add 33 (c291 h) (add 34 (c292 h) (add 25 (c12 h) (add 11 (c11 h) (add 10 (c114 h) (add 26 (c279 h) (add 27 (c305 h st hn) (add 12 (c58 h) (add 5 (c307 h st hn) (add 6 (c57 h) (add 20 (c25 h) (add 2 (c309 h st hn) (add 9 (c310 h st hn) (add 0 (c311 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c313 : Cut (flags t) 2199023394816 524304 := propagate (add 18 (c306 h st hn) (add 33 (c291 h) (add 34 (c292 h) (add 25 (c12 h) (add 11 (c11 h) (add 10 (c114 h) (add 27 (c305 h st hn) (add 12 (c58 h) (add 5 (c307 h st hn) (add 6 (c57 h) (add 20 (c25 h) (add 3 (c312 h st hn) (add 2 (c73 h st) (add 9 (c72 h st) (add 1 (c172 h) (add 0 (c277 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c314 : Cut (flags t) 2199023263744 524304 := propagate (add 27 (c305 h st hn) (add 34 (c292 h) (add 12 (c58 h) (add 5 (c307 h st hn) (add 6 (c57 h) (add 20 (c25 h) (add 18 (c306 h st hn) (add 33 (c291 h) (add 25 (c12 h) (add 11 (c11 h) (add 26 (c279 h) (add 10 (c114 h) (add 17 (c313 h st hn) (add 3 (c4 h) (add 9 (c119 h) (add 0 (c72 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c315 : Cut (flags t) 2199023263744 524288 := propagate (add 18 (c306 h st hn) (add 34 (c292 h) (add 33 (c291 h) (add 12 (c58 h) (add 5 (c307 h st hn) (add 4 (c314 h st hn) (add 11 (c61 h st) (add 25 (c13 h) (add 26 (c279 h) (add 0 (c69 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c316 : Cut (flags t) 2199023255552 524288 := propagate (add 18 (c306 h st hn) (add 27 (c305 h st hn) (add 34 (c292 h) (add 33 (c291 h) (add 13 (c315 h st hn) (add 6 (c22 h) (add 5 (c57 h) (add 4 (c60 h st) (add 12 (c307 h st hn) (add 25 (c12 h) (add 11 (c11 h) (add 26 (c279 h) (add 0 (c68 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c317 : Cut (flags t) 2199023255552 0 := propagate (add 34 (c292 h) (add 27 (c305 h st hn) (add 19 (c316 h st hn) (add 20 (c59 h) (add 6 (c25 h) (add 13 (c29 h) (add 5 (c57 h) (add 12 (c58 h) (add 0 (c307 h st hn) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c318 : Cut (flags t) 534528 201326640 := propagate (add 41 (c317 h st hn) (add 33 (c159 h) (add 34 (c52 h) (add 18 (c166 h) (add 25 (c12 h) (add 10 (c114 h) (add 12 (c17 h) (add 9 (c91 h) (add 3 (c72 h st) (add 2 (c71 h st) (add 6 (c28 h) (add 20 (c33 h) (add 17 (c95 h) (add 1 (c98 h) (add 0 (c101 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c319 : Cut (flags t) 534528 67108912 := propagate (add 41 (c317 h st hn) (add 33 (c159 h) (add 34 (c52 h) (add 18 (c166 h) (add 25 (c12 h) (add 10 (c114 h) (add 12 (c17 h) (add 9 (c91 h) (add 3 (c72 h st) (add 27 (c318 h st hn) (add 6 (c34 h) (add 0 (c137 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h in
private theorem c320 : Cut (flags t) 167780352 24 := propagate (add 6 (c34 h) (add 0 (c137 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c321 : Cut (flags t) 538656 16 := propagate (add 41 (c317 h st hn) (add 33 (c159 h) (add 34 (c52 h) (add 18 (c166 h) (add 25 (c12 h) (add 10 (c114 h) (add 9 (c91 h) (add 3 (c72 h st) (add 27 (c320 h) (add 6 (c28 h) (add 20 (c33 h) (add 0 (c54 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c322 : Cut (flags t) 35268704 25971397662 := propagate (add 41 (c317 h st hn) (add 9 (c97 hn) (add 0 (c99 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c323 : Cut (flags t) 35268704 25971397654 := propagate (add 3 (c322 h st hn) (add 9 (c100 h) (add 0 (c72 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c324 : Cut (flags t) 534528 67108880 := propagate (add 41 (c317 h st hn) (add 33 (c159 h) (add 34 (c52 h) (add 18 (c166 h) (add 25 (c12 h) (add 10 (c114 h) (add 5 (c319 h st hn) (add 12 (c321 h st hn) (add 27 (c147 h) (add 6 (c28 h) (add 20 (c33 h) (add 17 (c95 h) (add 1 (c98 h) (add 2 (c135 h) (add 0 (c323 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c325 : Cut (flags t) 102246496 25904416286 := propagate (add 41 (c317 h st hn) (add 12 (c118 hn) (add 0 (c321 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c326 : Cut (flags t) 534528 16 := propagate (add 41 (c317 h st hn) (add 34 (c52 h) (add 33 (c159 h) (add 18 (c166 h) (add 25 (c12 h) (add 10 (c114 h) (add 26 (c324 h st hn) (add 27 (c9 h) (add 6 (c28 h) (add 20 (c33 h) (add 1 (c98 h) (add 2 (c135 h) (add 17 (c120 h) (add 9 (c119 h) (add 3 (c72 h st) (add 5 (c112 h) (add 0 (c325 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c327 : Cut (flags t) 101853280 25904809502 := propagate (add 41 (c317 h st hn) (add 12 (c113 hn) (add 0 (c110 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c328 : Cut (flags t) 1059328 524288 := propagate (add 41 (c317 h st hn) (add 12 (c111 h) (add 0 (c91 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c329 : Cut (flags t) 100673536 134479888 := propagate (add 41 (c317 h st hn) (add 10 (c114 h) (add 19 (c326 h st hn) (add 34 (c52 h) (add 20 (c33 h) (add 9 (c328 h st hn) (add 3 (c72 h st) (add 5 (c112 h) (add 33 (c49 h) (add 2 (c71 h st) (add 6 (c28 h) (add 1 (c98 h) (add 17 (c108 h) (add 0 (c327 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c330 : Cut (flags t) 100673536 134217744 := propagate (add 41 (c317 h st hn) (add 10 (c114 h) (add 19 (c326 h st hn) (add 34 (c52 h) (add 20 (c33 h) (add 9 (c328 h st hn) (add 3 (c72 h st) (add 2 (c71 h st) (add 6 (c28 h) (add 1 (c98 h) (add 33 (c49 h) (add 5 (c112 h) (add 18 (c329 h st hn) (add 17 (c94 h) (add 12 (c81 h st) (add 0 (c116 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c331 : Cut (flags t) 33564704 134217744 := propagate (add 41 (c317 h st hn) (add 34 (c52 h) (add 20 (c33 h) (add 10 (c114 h) (add 26 (c330 h st hn) (add 19 (c326 h st hn) (add 9 (c328 h st hn) (add 3 (c72 h st) (add 17 (c4 h) (add 18 (c94 h) (add 2 (c71 h st) (add 6 (c28 h) (add 1 (c98 h) (add 12 (c82 h st) (add 33 (c48 h) (add 0 (c90 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c332 : Cut (flags t) 33564672 134217744 := propagate (add 41 (c317 h st hn) (add 10 (c114 h) (add 19 (c326 h st hn) (add 34 (c52 h) (add 20 (c33 h) (add 9 (c328 h st hn) (add 3 (c72 h st) (add 26 (c330 h st hn) (add 17 (c4 h) (add 18 (c94 h) (add 5 (c331 h st hn) (add 12 (c15 h) (add 0 (c68 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c333 : Cut (flags t) 33564672 16 := propagate (add 41 (c317 h st hn) (add 19 (c326 h st hn) (add 10 (c114 h) (add 27 (c332 h st hn) (add 33 (c160 h) (add 26 (c9 h) (add 3 (c320 h) (add 12 (c19 h) (add 9 (c72 h st) (add 0 (c91 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c334 : Cut (flags t) 134227968 16 := propagate (add 41 (c317 h st hn) (add 25 (c333 h st hn) (add 19 (c326 h st hn) (add 34 (c52 h) (add 6 (c34 h) (add 10 (c42 h) (add 20 (c27 h) (add 17 (c43 h) (add 9 (c328 h st hn) (add 2 (c71 h st) (add 3 (c72 h st) (add 18 (c154 h) (add 26 (c2 h) (add 33 (c12 h) (add 0 (c155 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c335 : Cut (flags t) 8589944832 1040 := propagate (add 41 (c317 h st hn) (add 25 (c333 h st hn) (add 27 (c334 h st hn) (add 19 (c326 h st hn) (add 34 (c52 h) (add 20 (c33 h) (add 9 (c328 h st hn) (add 3 (c72 h st) (add 17 (c3 h) (add 26 (c5 h) (add 2 (c71 h st) (add 6 (c28 h) (add 1 (c98 h) (add 12 (c48 h) (add 5 (c62 h st) (add 18 (c81 h st) (add 0 (c156 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c336 : Cut (flags t) 10240 5136 := propagate (add 41 (c317 h st hn) (add 25 (c333 h st hn) (add 34 (c52 h) (add 33 (c335 h st hn) (add 18 (c12 h) (add 19 (c326 h st hn) (add 27 (c334 h st hn) (add 20 (c33 h) (add 9 (c328 h st hn) (add 3 (c72 h st) (add 2 (c71 h st) (add 6 (c28 h) (add 5 (c16 h) (add 0 (c81 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c337 : Cut (flags t) 10240 1040 := propagate (add 41 (c317 h st hn) (add 19 (c326 h st hn) (add 34 (c52 h) (add 27 (c334 h st hn) (add 20 (c33 h) (add 9 (c328 h st hn) (add 2 (c71 h st) (add 6 (c28 h) (add 1 (c98 h) (add 25 (c333 h st hn) (add 3 (c72 h st) (add 26 (c5 h) (add 17 (c3 h) (add 33 (c335 h st hn) (add 18 (c12 h) (add 12 (c336 h st hn) (add 5 (c64 h st) (add 0 (c107 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c338 : Cut (flags t) 10240 8589934608 := propagate (add 41 (c317 h st hn) (add 10 (c337 h st hn) (add 12 (c85 h) (add 5 (c62 h st) (add 3 (c161 h) (add 26 (c96 h) (add 19 (c326 h st hn) (add 34 (c52 h) (add 27 (c334 h st hn) (add 20 (c33 h) (add 9 (c328 h st hn) (add 2 (c71 h st) (add 6 (c28 h) (add 1 (c98 h) (add 25 (c333 h st hn) (add 18 (c12 h) (add 17 (c104 h) (add 0 (c105 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c339 : Cut (flags t) 8590208032 167772160 := propagate (add 41 (c317 h st hn) (add 12 (c85 h) (add 26 (c96 h) (add 34 (c52 h) (add 20 (c33 h) (add 6 (c28 h) (add 17 (c104 h) (add 0 (c158 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c340 : Cut (flags t) 10240 16 := propagate (add 41 (c317 h st hn) (add 34 (c52 h) (add 19 (c326 h st hn) (add 25 (c333 h st hn) (add 27 (c334 h st hn) (add 6 (c28 h) (add 20 (c33 h) (add 1 (c98 h) (add 9 (c328 h st hn) (add 2 (c71 h st) (add 10 (c337 h st hn) (add 12 (c85 h) (add 26 (c96 h) (add 3 (c161 h) (add 5 (c62 h st) (add 33 (c338 h st hn) (add 18 (c339 h st hn) (add 17 (c155 h) (add 0 (c157 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c341 : Cut (flags t) 8192 17314086928 := propagate (add 41 (c317 h st hn) (add 11 (c340 h st hn) (add 6 (c92 h) (add 0 (c28 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c342 : Cut (flags t) 17179869184 134219864 := propagate (add 41 (c317 h st hn) (add 33 (c271 h) (add 20 (c26 h) (add 25 (c198 h) (add 18 (c53 h) (add 0 (c10 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c343 : Cut (flags t) 17214485600 8792180766 := propagate (add 41 (c317 h st hn) (add 9 (c200 hn) (add 0 (c202 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c344 : Cut (flags t) 1057792 262160 := propagate (add 41 (c317 h st hn) (add 27 (c42 h) (add 34 (c341 h st hn) (add 33 (c271 h) (add 11 (c340 h st hn) (add 25 (c10 h) (add 26 (c236 h) (add 12 (c96 h) (add 3 (c161 h) (add 6 (c342 h st hn) (add 1 (c1 h) (add 19 (c176 h) (add 17 (c203 h) (add 5 (c18 h) (add 2 (c195 h) (add 0 (c343 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c345 : Cut (flags t) 8256 1049088 := propagate (add 2 (c71 h st) (add 0 (c163 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c346 : Cut (flags t) 9216 262160 := propagate (add 41 (c317 h st hn) (add 11 (c340 h st hn) (add 27 (c42 h) (add 3 (c161 h) (add 34 (c341 h st hn) (add 6 (c342 h st hn) (add 33 (c271 h) (add 1 (c1 h) (add 25 (c10 h) (add 26 (c236 h) (add 12 (c96 h) (add 20 (c344 h st hn) (add 17 (c177 h) (add 9 (c345 h st) (add 5 (c181 h) (add 19 (c18 h) (add 2 (c190 h) (add 0 (c187 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c347 : Cut (flags t) 17213695488 0 := propagate (add 41 (c317 h st hn) (add 19 (c166 h) (add 33 (c271 h) (add 26 (c236 h) (add 0 (c183 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c348 : Cut (flags t) 17180276320 8826390554 := propagate (add 41 (c317 h st hn) (add 2 (c164 hn) (add 0 (c165 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c349 : Cut (flags t) 9216 67108880 := propagate (add 41 (c317 h st hn) (add 18 (c346 h st hn) (add 27 (c42 h) (add 34 (c341 h st hn) (add 11 (c340 h st hn) (add 3 (c161 h) (add 6 (c342 h st hn) (add 20 (c53 h) (add 9 (c345 h st) (add 25 (c347 h st hn) (add 17 (c204 h) (add 19 (c166 h) (add 33 (c271 h) (add 1 (c1 h) (add 12 (c96 h) (add 5 (c18 h) (add 0 (c348 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c350 : Cut (flags t) 17247381088 8759285786 := propagate (add 41 (c317 h st hn) (add 2 (c206 hn) (add 0 (c207 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c351 : Cut (flags t) 9216 16 := propagate (add 11 (c340 h st hn) (add 1 (c1 h) (add 27 (c42 h) (add 3 (c161 h) (add 34 (c341 h st hn) (add 33 (c271 h) (add 6 (c342 h st hn) (add 18 (c346 h st hn) (add 20 (c53 h) (add 19 (c166 h) (add 9 (c345 h st) (add 25 (c347 h st hn) (add 17 (c204 h) (add 26 (c349 h st hn) (add 12 (c235 h) (add 5 (c66 h st) (add 0 (c350 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c352 : Cut (flags t) 67379264 33558544 := propagate (add 41 (c317 h st hn) (add 11 (c340 h st hn) (add 34 (c92 h) (add 27 (c34 h) (add 17 (c204 h) (add 20 (c53 h) (add 9 (c345 h st) (add 19 (c166 h) (add 33 (c271 h) (add 1 (c98 h) (add 10 (c351 h st hn) (add 5 (c66 h st) (add 2 (c76 h st) (add 3 (c103 h) (add 0 (c205 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c353 : Cut (flags t) 67379296 33554448 := propagate (add 41 (c317 h st hn) (add 12 (c352 h st hn) (add 11 (c340 h st hn) (add 34 (c92 h) (add 27 (c34 h) (add 17 (c204 h) (add 20 (c53 h) (add 9 (c345 h st) (add 19 (c166 h) (add 33 (c271 h) (add 1 (c98 h) (add 10 (c351 h st hn) (add 3 (c103 h) (add 2 (c212 h) (add 0 (c211 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c354 : Cut (flags t) 17247384128 8759282746 := propagate (add 41 (c317 h st hn) (add 2 (c208 hn) (add 0 (c209 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c355 : Cut (flags t) 17247384136 8759282738 := propagate (add 41 (c317 h st hn) (add 2 (c210 hn) (add 0 (c73 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c356 : Cut (flags t) 17247384128 8759282738 := propagate (add 3 (c354 h st hn) (add 0 (c355 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c357 : Cut (flags t) 67379264 33554448 := propagate (add 11 (c340 h st hn) (add 34 (c92 h) (add 27 (c34 h) (add 17 (c204 h) (add 20 (c53 h) (add 9 (c345 h st) (add 19 (c166 h) (add 33 (c271 h) (add 1 (c98 h) (add 10 (c351 h st hn) (add 12 (c352 h st hn) (add 5 (c353 h st hn) (add 0 (c356 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c358 : Cut (flags t) 270400 33554448 := propagate (add 41 (c317 h st hn) (add 11 (c340 h st hn) (add 34 (c92 h) (add 20 (c53 h) (add 9 (c345 h st) (add 19 (c166 h) (add 33 (c271 h) (add 1 (c98 h) (add 27 (c34 h) (add 10 (c351 h st hn) (add 17 (c204 h) (add 26 (c357 h st hn) (add 3 (c5 h) (add 12 (c19 h) (add 5 (c18 h) (add 2 (c73 h st) (add 0 (c162 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c359 : Cut (flags t) 270400 16 := propagate (add 11 (c340 h st hn) (add 34 (c92 h) (add 27 (c34 h) (add 10 (c351 h st hn) (add 20 (c53 h) (add 25 (c358 h st hn) (add 17 (c184 h) (add 26 (c236 h) (add 3 (c4 h) (add 2 (c182 h) (add 0 (c73 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c360 : Cut (flags t) 17213563464 524288 := propagate (add 41 (c317 h st hn) (add 26 (c236 h) (add 33 (c271 h) (add 12 (c19 h) (add 5 (c18 h) (add 0 (c180 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c361 : Cut (flags t) 17213567560 4 := propagate (add 19 (c360 h st hn) (add 1 (c98 h) (add 5 (c180 h) (add 0 (c187 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c362 : Cut (flags t) 8264 1048592 := propagate (add 41 (c317 h st hn) (add 11 (c340 h st hn) (add 34 (c92 h) (add 33 (c271 h) (add 18 (c359 h st hn) (add 25 (c10 h) (add 17 (c177 h) (add 9 (c345 h st) (add 26 (c236 h) (add 1 (c98 h) (add 27 (c34 h) (add 10 (c351 h st hn) (add 2 (c73 h st) (add 19 (c360 h st hn) (add 12 (c361 h st hn) (add 5 (c17 h) (add 0 (c186 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c363 : Cut (flags t) 532544 1052688 := propagate (add 41 (c317 h st hn) (add 3 (c362 h st hn) (add 11 (c340 h st hn) (add 34 (c92 h) (add 33 (c271 h) (add 18 (c359 h st hn) (add 25 (c10 h) (add 17 (c177 h) (add 9 (c345 h st) (add 26 (c236 h) (add 1 (c98 h) (add 27 (c34 h) (add 10 (c351 h st hn) (add 5 (c17 h) (add 2 (c76 h st) (add 0 (c185 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c364 : Cut (flags t) 532576 1048592 := propagate (add 41 (c317 h st hn) (add 12 (c363 h st hn) (add 3 (c362 h st hn) (add 11 (c340 h st hn) (add 34 (c92 h) (add 33 (c271 h) (add 18 (c359 h st hn) (add 25 (c10 h) (add 17 (c177 h) (add 9 (c345 h st) (add 26 (c236 h) (add 1 (c98 h) (add 27 (c34 h) (add 10 (c351 h st hn) (add 2 (c39 h) (add 0 (c189 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c365 : Cut (flags t) 532544 1048592 := propagate (add 41 (c317 h st hn) (add 3 (c362 h st hn) (add 11 (c340 h st hn) (add 34 (c92 h) (add 33 (c271 h) (add 18 (c359 h st hn) (add 25 (c10 h) (add 17 (c177 h) (add 9 (c345 h st) (add 26 (c236 h) (add 1 (c98 h) (add 27 (c34 h) (add 10 (c351 h st hn) (add 12 (c363 h st hn) (add 5 (c364 h st hn) (add 2 (c187 h) (add 0 (c188 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c366 : Cut (flags t) 17213567584 8793099290 := propagate (add 41 (c317 h st hn) (add 2 (c178 hn) (add 0 (c179 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c367 : Cut (flags t) 8256 1048592 := propagate (add 41 (c317 h st hn) (add 11 (c340 h st hn) (add 34 (c92 h) (add 33 (c271 h) (add 18 (c359 h st hn) (add 25 (c10 h) (add 26 (c236 h) (add 1 (c98 h) (add 27 (c34 h) (add 10 (c351 h st hn) (add 9 (c345 h st) (add 17 (c177 h) (add 3 (c362 h st hn) (add 19 (c365 h st hn) (add 12 (c19 h) (add 5 (c18 h) (add 0 (c366 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c368 : Cut (flags t) 8256 16 := propagate (add 41 (c317 h st hn) (add 10 (c351 h st hn) (add 11 (c340 h st hn) (add 27 (c34 h) (add 34 (c92 h) (add 33 (c271 h) (add 18 (c359 h st hn) (add 25 (c10 h) (add 26 (c236 h) (add 20 (c367 h st hn) (add 19 (c176 h) (add 17 (c203 h) (add 9 (c119 h) (add 3 (c4 h) (add 0 (c72 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c369 : Cut (flags t) 17213423616 1104 := propagate (add 41 (c317 h st hn) (add 27 (c44 h) (add 3 (c198 h) (add 20 (c26 h) (add 2 (c73 h st) (add 0 (c265 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c370 : Cut (flags t) 17179869184 3152 := propagate (add 41 (c317 h st hn) (add 33 (c271 h) (add 25 (c369 h st hn) (add 18 (c10 h) (add 20 (c53 h) (add 2 (c251 h) (add 27 (c26 h) (add 3 (c73 h st) (add 0 (c267 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c371 : Cut (flags t) 8192 16 := propagate (add 41 (c317 h st hn) (add 11 (c340 h st hn) (add 10 (c351 h st hn) (add 6 (c368 h st hn) (add 34 (c370 h st hn) (add 27 (c28 h) (add 20 (c27 h) (add 25 (c125 h) (add 3 (c137 h) (add 33 (c160 h) (add 2 (c73 h st) (add 18 (c11 h) (add 0 (c154 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c372 : Cut (flags t) 169082880 8589934592 := propagate (add 41 (c317 h st hn) (add 19 (c166 h) (add 26 (c9 h) (add 0 (c138 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c373 : Cut (flags t) 135536640 17179869184 := propagate (add 4 (c371 h st hn) (add 5 (c60 h st) (add 33 (c47 h) (add 19 (c166 h) (add 25 (c372 h st hn) (add 11 (c125 h) (add 12 (c61 h st) (add 0 (c65 h st) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c374 : Cut (flags t) 202389552 25803753038 := propagate (add 41 (c317 h st hn) (add 19 (c151 hn) (add 0 (c56 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c375 : Cut (flags t) 8192 17213423680 := propagate (add 41 (c317 h st hn) (add 27 (c28 h) (add 20 (c27 h) (add 18 (c373 h st hn) (add 17 (c43 h) (add 10 (c42 h) (add 4 (c371 h st hn) (add 5 (c60 h st) (add 33 (c47 h) (add 11 (c13 h) (add 12 (c61 h st) (add 1 (c36 h) (add 9 (c91 h) (add 2 (c71 h st) (add 3 (c72 h st) (add 26 (c2 h) (add 0 (c374 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c376 : Cut (flags t) 10240 17179869248 := propagate (add 41 (c317 h st hn) (add 27 (c28 h) (add 25 (c375 h st hn) (add 26 (c9 h) (add 12 (c147 h) (add 20 (c27 h) (add 18 (c373 h st hn) (add 17 (c43 h) (add 10 (c42 h) (add 4 (c371 h st hn) (add 5 (c60 h st) (add 33 (c47 h) (add 19 (c67 h st) (add 1 (c36 h) (add 9 (c91 h) (add 2 (c71 h st) (add 3 (c72 h st) (add 0 (c148 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c377 : Cut (flags t) 8192 17179869248 := propagate (add 41 (c317 h st hn) (add 4 (c371 h st hn) (add 27 (c28 h) (add 20 (c27 h) (add 10 (c42 h) (add 18 (c373 h st hn) (add 11 (c376 h st hn) (add 9 (c74 h st) (add 0 (c88 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c378 : Cut (flags t) 135274496 64 := propagate (add 41 (c317 h st hn) (add 34 (c377 h st hn) (add 11 (c52 h) (add 4 (c371 h st hn) (add 5 (c60 h st) (add 25 (c44 h) (add 26 (c270 h) (add 10 (c42 h) (add 17 (c43 h) (add 12 (c147 h) (add 3 (c2 h) (add 9 (c74 h st) (add 2 (c75 h st) (add 1 (c269 h) (add 0 (c172 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c379 : Cut (flags t) 1056768 1088 := propagate (add 41 (c317 h st hn) (add 27 (c378 h st hn) (add 34 (c377 h st hn) (add 19 (c176 h) (add 11 (c52 h) (add 4 (c371 h st hn) (add 5 (c60 h st) (add 33 (c47 h) (add 9 (c74 h st) (add 2 (c75 h st) (add 12 (c111 h) (add 17 (c119 h) (add 1 (c172 h) (add 26 (c234 h) (add 3 (c173 h) (add 25 (c203 h) (add 0 (c5 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c380 : Cut (flags t) 1057280 64 := propagate (add 41 (c317 h st hn) (add 10 (c379 h st hn) (add 3 (c161 h) (add 1 (c1 h) (add 27 (c378 h st hn) (add 34 (c377 h st hn) (add 19 (c176 h) (add 4 (c371 h st hn) (add 5 (c60 h st) (add 12 (c111 h) (add 2 (c172 h) (add 26 (c235 h) (add 17 (c175 h) (add 25 (c201 h) (add 0 (c6 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c381 : Cut (flags t) 1060864 33816640 := propagate (add 41 (c317 h st hn) (add 34 (c377 h st hn) (add 27 (c378 h st hn) (add 17 (c213 h) (add 9 (c380 h st hn) (add 2 (c71 h st) (add 10 (c379 h st hn) (add 3 (c161 h) (add 1 (c1 h) (add 19 (c176 h) (add 11 (c52 h) (add 4 (c371 h st hn) (add 5 (c60 h st) (add 33 (c47 h) (add 26 (c235 h) (add 0 (c174 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c382 : Cut (flags t) 1056768 33816640 := propagate (add 41 (c317 h st hn) (add 9 (c380 h st hn) (add 2 (c71 h st) (add 10 (c379 h st hn) (add 3 (c161 h) (add 1 (c1 h) (add 27 (c378 h st hn) (add 34 (c377 h st hn) (add 19 (c176 h) (add 11 (c52 h) (add 4 (c371 h st hn) (add 5 (c60 h st) (add 33 (c47 h) (add 17 (c213 h) (add 12 (c381 h st hn) (add 26 (c19 h) (add 0 (c233 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c383 : Cut (flags t) 1056768 262208 := propagate (add 41 (c317 h st hn) (add 34 (c377 h st hn) (add 11 (c52 h) (add 4 (c371 h st hn) (add 5 (c60 h st) (add 33 (c47 h) (add 19 (c176 h) (add 27 (c378 h st hn) (add 10 (c379 h st hn) (add 1 (c1 h) (add 3 (c161 h) (add 9 (c380 h st hn) (add 2 (c71 h st) (add 25 (c382 h st hn) (add 26 (c236 h) (add 12 (c69 h st) (add 17 (c40 h) (add 0 (c199 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c384 : Cut (flags t) 17314230832 8691911758 := propagate (add 41 (c317 h st hn) (add 19 (c244 hn) (add 0 (c261 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c385 : Cut (flags t) 8192 262208 := propagate (add 41 (c317 h st hn) (add 34 (c377 h st hn) (add 11 (c52 h) (add 4 (c371 h st hn) (add 5 (c60 h st) (add 33 (c47 h) (add 20 (c383 h st hn) (add 27 (c26 h) (add 17 (c237 h) (add 25 (c44 h) (add 26 (c270 h) (add 10 (c42 h) (add 12 (c147 h) (add 9 (c74 h st) (add 2 (c75 h st) (add 3 (c246 h) (add 1 (c245 h) (add 0 (c384 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c386 : Cut (flags t) 8192 64 := propagate (add 41 (c317 h st hn) (add 4 (c371 h st hn) (add 5 (c60 h st) (add 33 (c47 h) (add 34 (c377 h st hn) (add 18 (c385 h st hn) (add 20 (c53 h) (add 19 (c166 h) (add 27 (c26 h) (add 25 (c44 h) (add 26 (c270 h) (add 10 (c42 h) (add 17 (c254 h) (add 0 (c298 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c387 : Cut (flags t) 401928 0 := propagate (add 41 (c317 h st hn) (add 6 (c386 h st hn) (add 27 (c34 h) (add 4 (c371 h st hn) (add 34 (c51 h) (add 20 (c33 h) (add 5 (c60 h st) (add 19 (c166 h) (add 11 (c50 h) (add 12 (c63 h st) (add 0 (c83 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c388 : Cut (flags t) 8192 100664320 := propagate (add 4 (c371 h st hn) (add 6 (c386 h st hn) (add 34 (c51 h) (add 27 (c34 h) (add 5 (c60 h st) (add 33 (c47 h) (add 17 (c7 h) (add 3 (c5 h) (add 9 (c72 h st) (add 18 (c387 h st hn) (add 11 (c13 h) (add 12 (c61 h st) (add 0 (c91 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c389 : Cut (flags t) 8192 33817600 := propagate (add 41 (c317 h st hn) (add 6 (c386 h st hn) (add 27 (c34 h) (add 4 (c371 h st hn) (add 34 (c51 h) (add 20 (c33 h) (add 26 (c388 h st hn) (add 5 (c60 h st) (add 3 (c103 h) (add 17 (c3 h) (add 19 (c120 h) (add 1 (c98 h) (add 33 (c47 h) (add 11 (c13 h) (add 12 (c61 h st) (add 9 (c328 h st hn) (add 2 (c71 h st) (add 0 (c102 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c390 : Cut (flags t) 8192 33555456 := propagate (add 41 (c317 h st hn) (add 6 (c386 h st hn) (add 27 (c34 h) (add 4 (c371 h st hn) (add 34 (c51 h) (add 20 (c33 h) (add 5 (c60 h st) (add 26 (c388 h st hn) (add 3 (c103 h) (add 17 (c3 h) (add 19 (c120 h) (add 18 (c389 h st hn) (add 11 (c50 h) (add 12 (c63 h st) (add 9 (c106 h) (add 0 (c74 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c391 : Cut (flags t) 100665360 0 := propagate (add 5 (c60 h st) (add 12 (c61 h st) (add 0 (c46 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c392 : Cut (flags t) 67117056 1024 := propagate (add 41 (c317 h st hn) (add 25 (c390 h st hn) (add 6 (c386 h st hn) (add 27 (c34 h) (add 4 (c371 h st hn) (add 34 (c51 h) (add 20 (c33 h) (add 5 (c60 h st) (add 11 (c391 h st) (add 9 (c74 h st) (add 18 (c88 h) (add 12 (c115 h) (add 19 (c166 h) (add 0 (c63 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c393 : Cut (flags t) 8704 1024 := propagate (add 41 (c317 h st hn) (add 25 (c390 h st hn) (add 6 (c386 h st hn) (add 27 (c34 h) (add 4 (c371 h st hn) (add 34 (c51 h) (add 20 (c33 h) (add 5 (c60 h st) (add 17 (c119 h) (add 18 (c94 h) (add 11 (c88 h) (add 12 (c61 h st) (add 0 (c91 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c394 : Cut (flags t) 8192 1024 := propagate (add 41 (c317 h st hn) (add 6 (c386 h st hn) (add 27 (c34 h) (add 4 (c371 h st hn) (add 34 (c51 h) (add 20 (c33 h) (add 5 (c60 h st) (add 25 (c390 h st hn) (add 26 (c392 h st hn) (add 9 (c393 h st hn) (add 11 (c74 h st) (add 12 (c61 h st) (add 18 (c50 h) (add 19 (c54 h) (add 0 (c67 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c395 : Cut (flags t) 34616432 25971788302 := propagate (add 41 (c317 h st hn) (add 18 (c86 hn) (add 0 (c93 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c396 : Cut (flags t) 33566720 512 := propagate (add 41 (c317 h st hn) (add 2 (c71 h st) (add 10 (c394 h st hn) (add 11 (c114 h) (add 3 (c161 h) (add 6 (c386 h st hn) (add 27 (c34 h) (add 4 (c371 h st hn) (add 34 (c51 h) (add 20 (c33 h) (add 1 (c98 h) (add 5 (c60 h st) (add 33 (c47 h) (add 19 (c54 h) (add 26 (c235 h) (add 17 (c89 h) (add 0 (c395 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c397 : Cut (flags t) 100663312 661504 := propagate (add 5 (c60 h st) (add 18 (c108 h) (add 0 (c63 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c398 : Cut (flags t) 33562624 512 := propagate (add 41 (c317 h st hn) (add 10 (c394 h st hn) (add 11 (c114 h) (add 3 (c161 h) (add 6 (c386 h st hn) (add 27 (c34 h) (add 4 (c371 h st hn) (add 34 (c51 h) (add 20 (c33 h) (add 1 (c98 h) (add 5 (c60 h st) (add 33 (c47 h) (add 2 (c71 h st) (add 12 (c396 h st hn) (add 26 (c96 h) (add 17 (c109 h) (add 19 (c397 h st) (add 18 (c166 h) (add 0 (c117 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c399 : Cut (flags t) 33562624 0 := propagate (add 41 (c317 h st hn) (add 10 (c394 h st hn) (add 6 (c386 h st hn) (add 27 (c34 h) (add 4 (c371 h st hn) (add 34 (c51 h) (add 20 (c33 h) (add 5 (c60 h st) (add 11 (c114 h) (add 9 (c398 h st hn) (add 12 (c87 h) (add 18 (c88 h) (add 19 (c111 h) (add 0 (c166 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c400 : Cut (flags t) 8192 0 := propagate (add 4 (c371 h st hn) (add 5 (c60 h st) (add 6 (c386 h st hn) (add 34 (c51 h) (add 10 (c394 h st hn) (add 25 (c399 h st hn) (add 11 (c84 h) (add 12 (c61 h st) (add 0 (c85 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c401 : Cut (flags t) 1056336 0 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 5 (c60 h st) (add 34 (c51 h) (add 27 (c122 h) (add 0 (c32 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c402 : Cut (flags t) 1056272 33554432 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 5 (c60 h st) (add 6 (c401 h st hn) (add 27 (c23 h) (add 34 (c24 h) (add 26 (c270 h) (add 18 (c38 h) (add 19 (c176 h) (add 0 (c70 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c403 : Cut (flags t) 16 1048576 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 6 (c21 h) (add 34 (c31 h) (add 0 (c51 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c404 : Cut (flags t) 1024 17213425664 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 27 (c32 h) (add 0 (c123 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c405 : Cut (flags t) 17315141168 8691517514 := propagate (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 2 (c264 hn) (add 0 (c262 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c406 : Cut (flags t) 5648 33554432 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 20 (c403 h st hn) (add 5 (c60 h st) (add 33 (c47 h) (add 3 (c161 h) (add 11 (c402 h st hn) (add 34 (c404 h st hn) (add 6 (c51 h) (add 18 (c53 h) (add 19 (c176 h) (add 27 (c23 h) (add 26 (c270 h) (add 17 (c43 h) (add 1 (c263 h) (add 0 (c405 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c407 : Cut (flags t) 1040 33558528 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 20 (c403 h st hn) (add 5 (c60 h st) (add 33 (c47 h) (add 11 (c61 h st) (add 34 (c404 h st hn) (add 6 (c51 h) (add 19 (c176 h) (add 27 (c23 h) (add 26 (c19 h) (add 0 (c270 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c408 : Cut (flags t) 1040 33556480 := propagate (add 13 (c400 h st hn) (add 12 (c407 h st hn) (add 9 (c406 h st hn) (add 20 (c403 h st hn) (add 34 (c192 h) (add 0 (c404 h st hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c409 : Cut (flags t) 135273584 25871122958 := propagate (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 18 (c121 hn) (add 0 (c65 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c410 : Cut (flags t) 135273584 25870598670 := propagate (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 19 (c409 h st hn) (add 18 (c166 h) (add 0 (c126 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c411 : Cut (flags t) 1040 17213423616 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 12 (c407 h st hn) (add 5 (c60 h st) (add 11 (c408 h st hn) (add 1 (c36 h) (add 9 (c406 h st hn) (add 2 (c71 h st) (add 20 (c403 h st hn) (add 33 (c47 h) (add 3 (c161 h) (add 27 (c32 h) (add 6 (c24 h) (add 17 (c43 h) (add 26 (c150 h) (add 0 (c410 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c412 : Cut (flags t) 1040 33554432 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 5 (c60 h st) (add 20 (c403 h st hn) (add 12 (c407 h st hn) (add 11 (c408 h st hn) (add 34 (c411 h st hn) (add 6 (c51 h) (add 18 (c53 h) (add 19 (c176 h) (add 27 (c23 h) (add 26 (c70 h st) (add 0 (c270 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c413 : Cut (flags t) 17179869184 88 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 27 (c23 h) (add 0 (c267 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c414 : Cut (flags t) 17315142656 33554432 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 3 (c161 h) (add 4 (c412 h st hn) (add 6 (c413 h st hn) (add 19 (c176 h) (add 18 (c53 h) (add 33 (c271 h) (add 26 (c270 h) (add 5 (c143 h) (add 17 (c43 h) (add 9 (c268 h) (add 2 (c71 h st) (add 1 (c132 h) (add 0 (c266 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c415 : Cut (flags t) 17180924960 100663808 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 27 (c414 h st hn) (add 17 (c213 h) (add 3 (c161 h) (add 4 (c412 h st hn) (add 6 (c413 h st hn) (add 19 (c176 h) (add 18 (c53 h) (add 33 (c271 h) (add 2 (c71 h st) (add 1 (c132 h) (add 0 (c168 hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c416 : Cut (flags t) 17180924960 100663296 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 27 (c414 h st hn) (add 17 (c213 h) (add 3 (c161 h) (add 4 (c412 h st hn) (add 6 (c413 h st hn) (add 19 (c176 h) (add 18 (c53 h) (add 33 (c271 h) (add 9 (c415 h st hn) (add 2 (c171 h) (add 1 (c170 h) (add 0 (c169 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c417 : Cut (flags t) 17180924960 33554432 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 27 (c414 h st hn) (add 17 (c213 h) (add 3 (c161 h) (add 4 (c412 h st hn) (add 6 (c413 h st hn) (add 19 (c176 h) (add 18 (c53 h) (add 33 (c271 h) (add 26 (c416 h st hn) (add 9 (c37 h) (add 1 (c217 h) (add 2 (c71 h st) (add 0 (c232 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c418 : Cut (flags t) 17180924928 33554432 := propagate (add 41 (c317 h st hn) (add 3 (c161 h) (add 4 (c412 h st hn) (add 6 (c413 h st hn) (add 19 (c176 h) (add 33 (c271 h) (add 27 (c414 h st hn) (add 17 (c213 h) (add 5 (c417 h st hn) (add 26 (c18 h) (add 1 (c230 h) (add 0 (c231 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c419 : Cut (flags t) 17180920832 33554944 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 33 (c271 h) (add 19 (c176 h) (add 12 (c418 h st hn) (add 26 (c19 h) (add 3 (c161 h) (add 4 (c412 h st hn) (add 6 (c413 h st hn) (add 5 (c62 h st) (add 27 (c270 h) (add 17 (c213 h) (add 1 (c217 h) (add 18 (c53 h) (add 2 (c71 h st) (add 0 (c216 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c420 : Cut (flags t) 17180920832 33554432 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 4 (c412 h st hn) (add 3 (c161 h) (add 33 (c271 h) (add 18 (c53 h) (add 19 (c176 h) (add 6 (c413 h st hn) (add 12 (c418 h st hn) (add 5 (c62 h st) (add 26 (c19 h) (add 27 (c270 h) (add 17 (c213 h) (add 1 (c217 h) (add 9 (c419 h st hn) (add 2 (c219 h) (add 0 (c218 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c421 : Cut (flags t) 0 17213423632 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 27 (c32 h) (add 6 (c24 h) (add 0 (c124 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c422 : Cut (flags t) 134144 34078720 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 4 (c412 h st hn) (add 34 (c421 h st hn) (add 20 (c420 h st hn) (add 27 (c30 h) (add 3 (c161 h) (add 6 (c413 h st hn) (add 26 (c270 h) (add 5 (c143 h) (add 12 (c139 h) (add 33 (c271 h) (add 9 (c243 h) (add 18 (c254 h) (add 2 (c71 h st) (add 1 (c132 h) (add 0 (c242 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c423 : Cut (flags t) 3072 33685504 := propagate (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 4 (c412 h st hn) (add 34 (c421 h st hn) (add 20 (c420 h st hn) (add 27 (c30 h) (add 3 (c161 h) (add 6 (c413 h st hn) (add 26 (c270 h) (add 5 (c143 h) (add 12 (c139 h) (add 18 (c237 h) (add 2 (c248 h) (add 9 (c71 h st) (add 0 (c250 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c424 : Cut (flags t) 3072 33554432 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 3 (c161 h) (add 4 (c412 h st hn) (add 34 (c421 h st hn) (add 6 (c413 h st hn) (add 33 (c271 h) (add 20 (c420 h st hn) (add 27 (c30 h) (add 26 (c270 h) (add 12 (c139 h) (add 5 (c143 h) (add 17 (c423 h st hn) (add 9 (c243 h) (add 19 (c422 h st hn) (add 2 (c71 h st) (add 1 (c258 h) (add 18 (c166 h) (add 0 (c260 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c425 : Cut (flags t) 17314354788 8692303896 := propagate (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 1 (c249 hn) (add 0 (c35 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c426 : Cut (flags t) 1024 33554432 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 3 (c161 h) (add 4 (c412 h st hn) (add 34 (c421 h st hn) (add 33 (c271 h) (add 6 (c413 h st hn) (add 11 (c424 h st hn) (add 18 (c10 h) (add 20 (c53 h) (add 19 (c166 h) (add 9 (c247 h) (add 27 (c30 h) (add 26 (c270 h) (add 12 (c139 h) (add 5 (c143 h) (add 17 (c254 h) (add 2 (c248 h) (add 0 (c425 h st hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c427 : Cut (flags t) 17179870208 0 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 25 (c426 h st hn) (add 3 (c161 h) (add 33 (c271 h) (add 11 (c197 h) (add 27 (c44 h) (add 26 (c236 h) (add 6 (c23 h) (add 20 (c30 h) (add 4 (c51 h) (add 18 (c53 h) (add 19 (c176 h) (add 9 (c192 h) (add 17 (c203 h) (add 12 (c19 h) (add 5 (c18 h) (add 2 (c195 h) (add 1 (c194 h) (add 0 (c193 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c428 : Cut (flags t) 168825968 25837308430 := propagate (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 19 (c142 hn) (add 0 (c128 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c429 : Cut (flags t) 1024 0 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 3 (c161 h) (add 25 (c426 h st hn) (add 34 (c427 h st hn) (add 27 (c32 h) (add 6 (c24 h) (add 20 (c31 h) (add 11 (c136 h) (add 17 (c43 h) (add 33 (c160 h) (add 26 (c9 h) (add 18 (c372 h st hn) (add 12 (c139 h) (add 5 (c143 h) (add 4 (c11 h) (add 9 (c130 h) (add 1 (c129 h) (add 2 (c71 h st) (add 0 (c428 h st hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c430 : Cut (flags t) 33558528 17180393984 := propagate (add 10 (c429 h st hn) (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 27 (c32 h) (add 33 (c160 h) (add 20 (c31 h) (add 18 (c372 h st hn) (add 6 (c24 h) (add 11 (c127 h) (add 26 (c9 h) (add 5 (c143 h) (add 4 (c67 h st) (add 2 (c135 h) (add 3 (c41 h) (add 17 (c43 h) (add 1 (c132 h) (add 0 (c131 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c431 : Cut (flags t) 33558528 17180393472 := propagate (add 10 (c429 h st hn) (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 27 (c32 h) (add 6 (c24 h) (add 26 (c9 h) (add 5 (c143 h) (add 33 (c160 h) (add 20 (c31 h) (add 18 (c372 h st hn) (add 11 (c127 h) (add 3 (c41 h) (add 17 (c43 h) (add 4 (c67 h st) (add 2 (c135 h) (add 9 (c430 h st hn) (add 1 (c134 h) (add 0 (c133 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c432 : Cut (flags t) 169351264 25837306396 := propagate (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 10 (c429 h st hn) (add 1 (c144 hn) (add 0 (c145 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c433 : Cut (flags t) 33558528 17179869184 := propagate (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 10 (c429 h st hn) (add 27 (c32 h) (add 6 (c24 h) (add 26 (c9 h) (add 5 (c143 h) (add 33 (c160 h) (add 20 (c31 h) (add 18 (c372 h st hn) (add 11 (c127 h) (add 3 (c41 h) (add 17 (c43 h) (add 19 (c431 h st hn) (add 9 (c146 h) (add 2 (c71 h st) (add 4 (c77 h st) (add 0 (c432 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c434 : Cut (flags t) 169347680 25837309980 := propagate (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 10 (c429 h st hn) (add 1 (c141 hn) (add 0 (c140 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c435 : Cut (flags t) 33554432 17179869184 := propagate (add 10 (c429 h st hn) (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 27 (c32 h) (add 6 (c24 h) (add 3 (c41 h) (add 20 (c31 h) (add 17 (c43 h) (add 11 (c127 h) (add 33 (c160 h) (add 26 (c9 h) (add 18 (c372 h st hn) (add 5 (c143 h) (add 12 (c433 h st hn) (add 2 (c80 h st) (add 4 (c61 h st) (add 9 (c79 h st) (add 19 (c19 h) (add 0 (c434 h st hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c436 : Cut (flags t) 2048 17179869184 := propagate (add 10 (c429 h st hn) (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 25 (c435 h st hn) (add 4 (c421 h st hn) (add 5 (c60 h st) (add 33 (c47 h) (add 20 (c31 h) (add 27 (c32 h) (add 6 (c24 h) (add 17 (c43 h) (add 3 (c41 h) (add 26 (c2 h) (add 19 (c55 h) (add 2 (c78 h st) (add 9 (c77 h st) (add 12 (c61 h st) (add 1 (c36 h) (add 18 (c65 h st) (add 0 (c149 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c437 : Cut (flags t) 202642032 25804015628 := propagate (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 10 (c429 h st hn) (add 1 (c152 hn) (add 0 (c153 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c438 : Cut (flags t) 0 17179869184 := propagate (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 10 (c429 h st hn) (add 27 (c32 h) (add 6 (c24 h) (add 20 (c31 h) (add 17 (c43 h) (add 3 (c41 h) (add 25 (c435 h st hn) (add 4 (c421 h st hn) (add 26 (c2 h) (add 5 (c60 h st) (add 9 (c77 h st) (add 2 (c78 h st) (add 19 (c55 h) (add 33 (c47 h) (add 11 (c436 h st hn) (add 18 (c13 h) (add 12 (c63 h st) (add 0 (c437 h st hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c439 : Cut (flags t) 8589934592 0 := propagate (add 34 (c438 h st hn) (add 0 (c271 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c440 : Cut (flags t) 134355552 102498330 := propagate (add 34 (c438 h st hn) (add 41 (c317 h st hn) (add 33 (c439 h st hn) (add 13 (c400 h st hn) (add 10 (c429 h st hn) (add 2 (c239 hn) (add 0 (c241 hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c441 : Cut (flags t) 134222400 34078720 := propagate (add 13 (c400 h st hn) (add 41 (c317 h st hn) (add 33 (c439 h st hn) (add 10 (c429 h st hn) (add 34 (c438 h st hn) (add 3 (c41 h) (add 26 (c270 h) (add 17 (c2 h) (add 18 (c254 h) (add 20 (c43 h) (add 5 (c143 h) (add 11 (c253 h) (add 4 (c51 h) (add 1 (c240 h) (add 0 (c440 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c442 : Cut (flags t) 134221888 34078720 := propagate (add 10 (c429 h st hn) (add 13 (c400 h st hn) (add 34 (c438 h st hn) (add 33 (c439 h st hn) (add 41 (c317 h st hn) (add 3 (c41 h) (add 26 (c270 h) (add 17 (c2 h) (add 20 (c43 h) (add 5 (c143 h) (add 11 (c253 h) (add 4 (c51 h) (add 18 (c254 h) (add 9 (c441 h st hn) (add 2 (c71 h st) (add 1 (c132 h) (add 0 (c238 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c443 : Cut (flags t) 134221888 33554944 := propagate (add 10 (c429 h st hn) (add 13 (c400 h st hn) (add 33 (c439 h st hn) (add 41 (c317 h st hn) (add 34 (c438 h st hn) (add 19 (c442 h st hn) (add 18 (c166 h) (add 3 (c41 h) (add 26 (c270 h) (add 17 (c2 h) (add 20 (c43 h) (add 5 (c143 h) (add 11 (c253 h) (add 4 (c51 h) (add 2 (c71 h st) (add 1 (c258 h) (add 0 (c257 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c444 : Cut (flags t) 134221888 33554432 := propagate (add 10 (c429 h st hn) (add 13 (c400 h st hn) (add 33 (c439 h st hn) (add 41 (c317 h st hn) (add 34 (c438 h st hn) (add 3 (c41 h) (add 26 (c270 h) (add 17 (c2 h) (add 20 (c43 h) (add 5 (c143 h) (add 11 (c253 h) (add 4 (c51 h) (add 19 (c442 h st hn) (add 18 (c166 h) (add 9 (c443 h st hn) (add 1 (c240 h) (add 2 (c39 h) (add 0 (c259 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c445 : Cut (flags t) 134875744 101978140 := propagate (add 34 (c438 h st hn) (add 41 (c317 h st hn) (add 33 (c439 h st hn) (add 13 (c400 h st hn) (add 10 (c429 h st hn) (add 1 (c256 hn) (add 0 (c255 hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c446 : Cut (flags t) 134217792 33554432 := propagate (add 34 (c438 h st hn) (add 10 (c429 h st hn) (add 13 (c400 h st hn) (add 33 (c439 h st hn) (add 41 (c317 h st hn) (add 4 (c51 h) (add 11 (c253 h) (add 26 (c270 h) (add 3 (c41 h) (add 17 (c2 h) (add 5 (c143 h) (add 20 (c43 h) (add 12 (c444 h st hn) (add 2 (c80 h st) (add 9 (c79 h st) (add 19 (c19 h) (add 18 (c166 h) (add 0 (c445 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c447 : Cut (flags t) 68291168 168562716 := propagate (add 34 (c438 h st hn) (add 41 (c317 h st hn) (add 33 (c439 h st hn) (add 13 (c400 h st hn) (add 10 (c429 h st hn) (add 1 (c215 hn) (add 0 (c214 hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c448 : Cut (flags t) 64 33558528 := propagate (add 34 (c438 h st hn) (add 33 (c439 h st hn) (add 41 (c317 h st hn) (add 10 (c429 h st hn) (add 13 (c400 h st hn) (add 4 (c51 h) (add 27 (c446 h st hn) (add 20 (c30 h) (add 18 (c53 h) (add 11 (c10 h) (add 19 (c176 h) (add 17 (c213 h) (add 5 (c62 h st) (add 9 (c79 h st) (add 26 (c19 h) (add 2 (c80 h st) (add 3 (c103 h) (add 0 (c447 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c449 : Cut (flags t) 608 33554440 := propagate (add 10 (c429 h st hn) (add 13 (c400 h st hn) (add 33 (c439 h st hn) (add 41 (c317 h st hn) (add 34 (c438 h st hn) (add 12 (c448 h st hn) (add 4 (c51 h) (add 27 (c446 h st hn) (add 20 (c30 h) (add 18 (c53 h) (add 11 (c10 h) (add 19 (c176 h) (add 17 (c213 h) (add 26 (c5 h) (add 2 (c229 h) (add 1 (c228 h) (add 0 (c227 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c450 : Cut (flags t) 608 33554432 := propagate (add 10 (c429 h st hn) (add 13 (c400 h st hn) (add 33 (c439 h st hn) (add 41 (c317 h st hn) (add 34 (c438 h st hn) (add 12 (c448 h st hn) (add 4 (c51 h) (add 27 (c446 h st hn) (add 20 (c30 h) (add 18 (c53 h) (add 11 (c10 h) (add 19 (c176 h) (add 17 (c213 h) (add 3 (c449 h st hn) (add 1 (c0 h) (add 2 (c73 h st) (add 26 (c103 h) (add 0 (c167 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c451 : Cut (flags t) 96 33554432 := propagate (add 10 (c429 h st hn) (add 13 (c400 h st hn) (add 33 (c439 h st hn) (add 41 (c317 h st hn) (add 34 (c438 h st hn) (add 12 (c448 h st hn) (add 4 (c51 h) (add 27 (c446 h st hn) (add 20 (c30 h) (add 18 (c53 h) (add 11 (c10 h) (add 19 (c176 h) (add 17 (c213 h) (add 9 (c450 h st hn) (add 2 (c71 h st) (add 3 (c72 h st) (add 1 (c132 h) (add 26 (c5 h) (add 0 (c222 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c452 : Cut (flags t) 68294720 168559164 := propagate (add 34 (c438 h st hn) (add 41 (c317 h st hn) (add 33 (c439 h st hn) (add 13 (c400 h st hn) (add 10 (c429 h st hn) (add 1 (c220 hn) (add 0 (c221 hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c453 : Cut (flags t) 64 33554944 := propagate (add 33 (c439 h st hn) (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 34 (c438 h st hn) (add 10 (c429 h st hn) (add 27 (c446 h st hn) (add 20 (c30 h) (add 19 (c176 h) (add 5 (c451 h st hn) (add 2 (c225 h) (add 26 (c18 h) (add 12 (c448 h st hn) (add 4 (c51 h) (add 18 (c53 h) (add 11 (c10 h) (add 17 (c213 h) (add 3 (c72 h st) (add 0 (c452 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c454 : Cut (flags t) 68295232 168558652 := propagate (add 34 (c438 h st hn) (add 41 (c317 h st hn) (add 33 (c439 h st hn) (add 13 (c400 h st hn) (add 10 (c429 h st hn) (add 1 (c224 hn) (add 0 (c223 hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c455 : Cut (flags t) 68295232 168558644 := propagate (add 41 (c317 h st hn) (add 33 (c439 h st hn) (add 34 (c438 h st hn) (add 13 (c400 h st hn) (add 10 (c429 h st hn) (add 3 (c454 h st hn) (add 1 (c0 h) (add 0 (c226 hn) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c456 : Cut (flags t) 64 33554432 := propagate (add 13 (c400 h st hn) (add 34 (c438 h st hn) (add 33 (c439 h st hn) (add 41 (c317 h st hn) (add 4 (c51 h) (add 27 (c446 h st hn) (add 20 (c30 h) (add 17 (c213 h) (add 18 (c53 h) (add 19 (c176 h) (add 11 (c10 h) (add 12 (c448 h st hn) (add 5 (c451 h st hn) (add 26 (c18 h) (add 2 (c225 h) (add 9 (c453 h st hn) (add 0 (c455 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c457 : Cut (flags t) 0 33554432 := propagate (add 13 (c400 h st hn) (add 33 (c439 h st hn) (add 10 (c429 h st hn) (add 41 (c317 h st hn) (add 34 (c438 h st hn) (add 6 (c456 h st hn) (add 20 (c21 h) (add 27 (c23 h) (add 18 (c53 h) (add 19 (c176 h) (add 17 (c43 h) (add 11 (c253 h) (add 26 (c270 h) (add 3 (c2 h) (add 12 (c19 h) (add 5 (c18 h) (add 2 (c73 h st) (add 4 (c70 h st) (add 0 (c265 h) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c458 : Cut (flags t) 0 2048 := propagate (add 25 (c457 h st hn) (add 13 (c400 h st hn) (add 34 (c438 h st hn) (add 10 (c429 h st hn) (add 0 (c191 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c459 : Cut (flags t) 134217728 0 := propagate (add 25 (c457 h st hn) (add 34 (c438 h st hn) (add 0 (c44 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c460 : Cut (flags t) 67108864 0 := propagate (add 25 (c457 h st hn) (add 34 (c438 h st hn) (add 0 (c236 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c461 : Cut (flags t) 0 64 := propagate (add 27 (c459 h st hn) (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 0 (c23 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c462 : Cut (flags t) 0 1048576 := propagate (add 27 (c459 h st hn) (add 41 (c317 h st hn) (add 13 (c400 h st hn) (add 0 (c30 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c463 : Cut (flags t) 16 0 := propagate (add 6 (c461 h st hn) (add 34 (c438 h st hn) (add 0 (c51 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c464 : Cut (flags t) 262144 0 := propagate (add 20 (c462 h st hn) (add 34 (c438 h st hn) (add 0 (c53 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c465 : Cut (flags t) 524288 0 := propagate (add 20 (c462 h st hn) (add 34 (c438 h st hn) (add 0 (c176 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c466 : Cut (flags t) 131072 0 := propagate (add 19 (c465 h st hn) (add 41 (c317 h st hn) (add 33 (c439 h st hn) (add 25 (c457 h st hn) (add 20 (c462 h st hn) (add 26 (c460 h st hn) (add 34 (c438 h st hn) (add 0 (c203 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c467 : Cut (flags t) 0 4096 := propagate (add 19 (c465 h st hn) (add 41 (c317 h st hn) (add 26 (c460 h st hn) (add 33 (c439 h st hn) (add 0 (c19 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c468 : Cut (flags t) 0 32 := propagate (add 19 (c465 h st hn) (add 41 (c317 h st hn) (add 26 (c460 h st hn) (add 33 (c439 h st hn) (add 0 (c18 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c469 : Cut (flags t) 0 8 := propagate (add 17 (c466 h st hn) (add 27 (c459 h st hn) (add 26 (c460 h st hn) (add 10 (c429 h st hn) (add 0 (c4 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c470 : Cut (flags t) 2 0 := propagate (add 3 (c469 h st hn) (add 6 (c461 h st hn) (add 0 (c0 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c471 : Cut (flags t) 4 0 := propagate (add 3 (c469 h st hn) (add 10 (c429 h st hn) (add 0 (c73 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c472 : Cut (flags t) 0 512 := propagate (add 3 (c469 h st hn) (add 10 (c429 h st hn) (add 0 (c72 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c473 : Cut (flags t) 0 0 := propagate (add 1 (c470 h st hn) (add 3 (c469 h st hn) (add 6 (c461 h st hn) (add 5 (c468 h st hn) (add 11 (c458 h st hn) (add 12 (c467 h st hn) (add 20 (c462 h st hn) (add 25 (c457 h st hn) (add 34 (c438 h st hn) (add 41 (c317 h st hn) (add 33 (c439 h st hn) (add 27 (c459 h st hn) (add 9 (c472 h st hn) (add 19 (c465 h st hn) (add 18 (c464 h st hn) (add 26 (c460 h st hn) (add 13 (c400 h st hn) (add 17 (c466 h st hn) (add 10 (c429 h st hn) (add 4 (c463 h st hn) (add 2 (c471 h st hn) (add 0 (c196 hn) (nil (flags t)))))))))))))))))))))))) (by decide +kernel)
include h st in
theorem cover : Canon 9 t := by
  by_contra hn
  exact c473 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K9
