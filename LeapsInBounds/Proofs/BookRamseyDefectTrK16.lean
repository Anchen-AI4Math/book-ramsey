module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K16
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 16 t) (st : Stable 16 t) (hn : ¬ Canon 16 t)
include h in
private theorem c0 : Cut (flags t) 0 126 := h.rowCut 0 (by decide +kernel)
include h in
private theorem c1 : Cut (flags t) 0 918020 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c2 : Cut (flags t) 0 1442308 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c3 : Cut (flags t) 0 1704452 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c4 : Cut (flags t) 0 1835524 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c5 : Cut (flags t) 0 1966084 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c6 : Cut (flags t) 393220 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c7 : Cut (flags t) 1573376 0 := h.colCut 2 1 (by decide +kernel)
include h in
private theorem c8 : Cut (flags t) 0 100795400 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c9 : Cut (flags t) 0 167904264 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c10 : Cut (flags t) 0 201458696 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c11 : Cut (flags t) 0 234882056 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c12 : Cut (flags t) 0 235012104 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c13 : Cut (flags t) 234881024 0 := h.colCut 3 2 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 0 8623753232 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 0 25803360272 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 0 25803620368 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 0 25803622400 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 25803358208 0 := h.colCut 4 2 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 0 8657571872 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 0 2199090892832 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 0 2207613718560 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 0 2207680303136 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 0 2207680823328 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 0 2207680827392 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 2207680299008 0 := h.colCut 5 2 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 0 2216337350720 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 0 2216338391104 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 0 2216338399232 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 2216337342464 0 := h.colCut 6 2 (by decide +kernel)
include h in
private theorem c30 : Cut (flags t) 786484 0 := h.pairCut 0 2 (by decide +kernel)
include h in
private theorem c31 : Cut (flags t) 1572964 0 := h.pairCut 0 2 (by decide +kernel)
include h in
private theorem c32 : Cut (flags t) 8589936690 0 := h.pairCut 0 4 (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 17179871314 0 := h.pairCut 0 4 (by decide +kernel)
include h in
private theorem c34 : Cut (flags t) 25769803888 0 := h.pairCut 0 4 (by decide +kernel)
include h in
private theorem c35 : Cut (flags t) 396800 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c36 : Cut (flags t) 8657050624 0 := h.pairCut 1 5 (by decide +kernel)
include h in
private theorem c37 : Cut (flags t) 1057346 0 := h.pairCut 1 6 (by decide +kernel)
include h in
private theorem c38 : Cut (flags t) 134227010 0 := h.pairCut 1 6 (by decide +kernel)
include h in
private theorem c39 : Cut (flags t) 17179879490 0 := h.pairCut 1 6 (by decide +kernel)
include h in
private theorem c40 : Cut (flags t) 67765760 0 := h.pairCut 2 3 (by decide +kernel)
include h in
private theorem c41 : Cut (flags t) 8590723584 0 := h.pairCut 2 4 (by decide +kernel)
include h in
private theorem c42 : Cut (flags t) 17181182464 0 := h.pairCut 2 4 (by decide +kernel)
include h in
private theorem c43 : Cut (flags t) 67764260 0 := h.pairCut 2 5 (by decide +kernel)
include h in
private theorem c44 : Cut (flags t) 8657439744 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c45 : Cut (flags t) 25971133440 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c46 : Cut (flags t) 33557504 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c47 : Cut (flags t) 33947648 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c48 : Cut (flags t) 8690597888 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c49 : Cut (flags t) 17347641344 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c50 : Cut (flags t) 8590727168 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c51 : Cut (flags t) 17179879504 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c52 : Cut (flags t) 17181179984 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c53 : Cut (flags t) 17181190144 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c54 : Cut (flags t) 202899552 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c55 : Cut (flags t) 25771376736 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c56 : Cut (flags t) 2199023255648 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c57 : Cut (flags t) 2199024828416 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c58 : Cut (flags t) 2199224582144 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c59 : Cut (flags t) 2224793059328 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c60 : Cut (flags t) 32 64 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c61 : Cut (flags t) 4192 8192 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c62 : Cut (flags t) 4096 8288 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c63 : Cut (flags t) 524384 1060864 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c64 : Cut (flags t) 524288 1060960 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c65 : Cut (flags t) 68681824 134230016 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c66 : Cut (flags t) 67108960 135802880 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c67 : Cut (flags t) 67108864 135802976 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c68 : Cut (flags t) 8 16 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c69 : Cut (flags t) 1024 2072 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c70 : Cut (flags t) 134144 262168 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c71 : Cut (flags t) 131072 265240 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c72 : Cut (flags t) 67505152 8589934616 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c73 : Cut (flags t) 67111936 8590327832 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c74 : Cut (flags t) 67502080 8589937688 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c75 : Cut (flags t) 134614016 25769803800 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c76 : Cut (flags t) 4 512 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c77 : Cut (flags t) 16 12800 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c78 : Cut (flags t) 20 12288 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c79 : Cut (flags t) 48 5632 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c80 : Cut (flags t) 52 5120 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c81 : Cut (flags t) 32 13824 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c82 : Cut (flags t) 36 13312 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c83 : Cut (flags t) 112 6656 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c84 : Cut (flags t) 116 6144 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c85 : Cut (flags t) 80 7680 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c86 : Cut (flags t) 84 7168 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c87 : Cut (flags t) 142964 528392 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c88 : Cut (flags t) 142448 528908 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c89 : Cut (flags t) 134240 537116 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c90 : Cut (flags t) 141908 529448 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c91 : Cut (flags t) 141392 529964 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c92 : Cut (flags t) 265828 1585176 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c93 : Cut (flags t) 135531616 2207613858332 := symCut h.toModel st (![1,0,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c94 : Cut (flags t) 1104 6692 := symCut h.toModel st (![1,0,2,5,6,4,3]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c95 : Cut (flags t) 1620 6176 := symCut h.toModel st (![1,0,2,5,6,4,3]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c96 : Cut (flags t) 80 11776 := symCut h.toModel st (![1,0,2,6,5,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c97 : Cut (flags t) 84 11264 := symCut h.toModel st (![1,0,2,6,5,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c98 : Cut (flags t) 136272 1059372 := symCut h.toModel st (![1,0,2,6,5,4,3]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c99 : Cut (flags t) 398416 535084 := symCut h.toModel st (![1,0,2,6,5,4,3]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c100 : Cut (flags t) 68293712 2216203921964 := symCut h.toModel st (![1,0,2,6,5,4,3]) (![1,0,2]) (by decide +kernel)
include h in
private theorem c101 : Cut (flags t) 12288 0 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c102 : Cut (flags t) 24 0 := h.momentCut {0,3,4} {0} (1) (by decide +kernel)
include hn in
private theorem c103 : Cut (flags t) 666736 2225029255694 := reject hn (by decide +kernel)
include h in
private theorem c104 : Cut (flags t) 10322 0 := h.momentCut {0,1,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c105 : Cut (flags t) 132608 14 := h.momentCut {1,2,3} {1} (1) (by decide +kernel)
include h in
private theorem c106 : Cut (flags t) 667252 0 := h.totalCut (by decide +kernel)
include h in
private theorem c107 : Cut (flags t) 927346 0 := h.totalCut (by decide +kernel)
include h in
private theorem c108 : Cut (flags t) 393216 17315135488 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c109 : Cut (flags t) 1572864 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c110 : Cut (flags t) 1969248 2225027953182 := reject hn (by decide +kernel)
include hn in
private theorem c111 : Cut (flags t) 1969250 2225027953180 := reject hn (by decide +kernel)
include h in
private theorem c112 : Cut (flags t) 528384 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include hn in
private theorem c113 : Cut (flags t) 1971282 2225027951148 := reject hn (by decide +kernel)
include h in
private theorem c114 : Cut (flags t) 1973314 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c115 : Cut (flags t) 1977440 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c116 : Cut (flags t) 33554448 0 := h.momentCut {0,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c117 : Cut (flags t) 33685504 17315135488 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include hn in
private theorem c118 : Cut (flags t) 67120756 2224962801674 := reject hn (by decide +kernel)
include hn in
private theorem c119 : Cut (flags t) 67250800 2224962671630 := reject hn (by decide +kernel)
include hn in
private theorem c120 : Cut (flags t) 67380848 2224962541582 := reject hn (by decide +kernel)
include hn in
private theorem c121 : Cut (flags t) 67380850 2224962541580 := reject hn (by decide +kernel)
include h in
private theorem c122 : Cut (flags t) 264704 22 := h.momentCut {1,2,4} {1} (1) (by decide +kernel)
include h in
private theorem c123 : Cut (flags t) 11778 0 := h.momentCut {0,1,2,3,4,6} ∅ (2) (by decide +kernel)
include h in
private theorem c124 : Cut (flags t) 264704 8590462976 := h.momentCut {1,2,4} {0} (1) (by decide +kernel)
include h in
private theorem c125 : Cut (flags t) 524800 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include hn in
private theorem c126 : Cut (flags t) 67645012 2224962277418 := reject hn (by decide +kernel)
include hn in
private theorem c127 : Cut (flags t) 67645040 2224962277390 := reject hn (by decide +kernel)
include h in
private theorem c128 : Cut (flags t) 67645044 0 := h.totalCut (by decide +kernel)
include h in
private theorem c129 : Cut (flags t) 67764224 5632 := h.momentCut {2,3,5} {2} (1) (by decide +kernel)
include h in
private theorem c130 : Cut (flags t) 67764224 8623751168 := h.momentCut {2,3,5} {1} (1) (by decide +kernel)
include hn in
private theorem c131 : Cut (flags t) 67905106 2224962017324 := reject hn (by decide +kernel)
include hn in
private theorem c132 : Cut (flags t) 67905136 2224962017294 := reject hn (by decide +kernel)
include h in
private theorem c133 : Cut (flags t) 67905138 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c134 : Cut (flags t) 67906624 2224962015806 := reject hn (by decide +kernel)
include h in
private theorem c135 : Cut (flags t) 8258 2199024308772 := h.momentCut {0,1,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c136 : Cut (flags t) 67906640 2224962015790 := reject hn (by decide +kernel)
include hn in
private theorem c137 : Cut (flags t) 67906656 2224962015774 := reject hn (by decide +kernel)
include hn in
private theorem c138 : Cut (flags t) 67906658 2224962015772 := reject hn (by decide +kernel)
include hn in
private theorem c139 : Cut (flags t) 67906672 2224962015758 := reject hn (by decide +kernel)
include h in
private theorem c140 : Cut (flags t) 67907140 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c141 : Cut (flags t) 67907184 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c142 : Cut (flags t) 68161136 2224961761294 := reject hn (by decide +kernel)
include hn in
private theorem c143 : Cut (flags t) 68161138 2224961761292 := reject hn (by decide +kernel)
include h in
private theorem c144 : Cut (flags t) 4608 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c145 : Cut (flags t) 7682 0 := h.momentCut {0,1,2,3,4,5} ∅ (2) (by decide +kernel)
include h in
private theorem c146 : Cut (flags t) 20 8590458912 := h.momentCut {0,2,4} {0} (1) (by decide +kernel)
include h in
private theorem c147 : Cut (flags t) 1057280 0 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c148 : Cut (flags t) 68291184 2224961631246 := reject hn (by decide +kernel)
include hn in
private theorem c149 : Cut (flags t) 68291186 2224961631244 := reject hn (by decide +kernel)
include h in
private theorem c150 : Cut (flags t) 68292210 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c151 : Cut (flags t) 68294736 2224961627694 := reject hn (by decide +kernel)
include h in
private theorem c152 : Cut (flags t) 2066 33818124 := h.momentCut {0,1,4} ∅ (1) (by decide +kernel)
include hn in
private theorem c153 : Cut (flags t) 68295250 2224961627180 := reject hn (by decide +kernel)
include h in
private theorem c154 : Cut (flags t) 67113984 42 := h.momentCut {1,3,5} {2} (1) (by decide +kernel)
include h in
private theorem c155 : Cut (flags t) 67116032 2216337350656 := h.momentCut {1,3,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c156 : Cut (flags t) 68421232 2224961501198 := reject hn (by decide +kernel)
include hn in
private theorem c157 : Cut (flags t) 68421234 2224961501196 := reject hn (by decide +kernel)
include hn in
private theorem c158 : Cut (flags t) 68422752 2224961499678 := reject hn (by decide +kernel)
include hn in
private theorem c159 : Cut (flags t) 68422754 2224961499676 := reject hn (by decide +kernel)
include h in
private theorem c160 : Cut (flags t) 262160 8590458912 := h.momentCut {0,2,4} {0} (1) (by decide +kernel)
include hn in
private theorem c161 : Cut (flags t) 68430944 2224961491486 := reject hn (by decide +kernel)
include hn in
private theorem c162 : Cut (flags t) 68430946 2224961491484 := reject hn (by decide +kernel)
include hn in
private theorem c163 : Cut (flags t) 68430960 2224961491470 := reject hn (by decide +kernel)
include hn in
private theorem c164 : Cut (flags t) 68551280 2224961371150 := reject hn (by decide +kernel)
include h in
private theorem c165 : Cut (flags t) 68551282 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c166 : Cut (flags t) 68556864 2224961365566 := reject hn (by decide +kernel)
include hn in
private theorem c167 : Cut (flags t) 68556866 2224961365564 := reject hn (by decide +kernel)
include h in
private theorem c168 : Cut (flags t) 68557378 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c169 : Cut (flags t) 68560992 2224961361438 := reject hn (by decide +kernel)
include h in
private theorem c170 : Cut (flags t) 8258 134218760 := h.momentCut {0,1,6} {1} (1) (by decide +kernel)
include hn in
private theorem c171 : Cut (flags t) 68947008 2224960975422 := reject hn (by decide +kernel)
include hn in
private theorem c172 : Cut (flags t) 68947010 2224960975420 := reject hn (by decide +kernel)
include h in
private theorem c173 : Cut (flags t) 67113984 8623491072 := h.momentCut {1,3,5} {1} (1) (by decide +kernel)
include h in
private theorem c174 : Cut (flags t) 1572864 100 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c175 : Cut (flags t) 68955200 2224960967230 := reject hn (by decide +kernel)
include h in
private theorem c176 : Cut (flags t) 68955202 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c177 : Cut (flags t) 68955216 2224960967214 := reject hn (by decide +kernel)
include h in
private theorem c178 : Cut (flags t) 68955232 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c179 : Cut (flags t) 100663296 917504 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c180 : Cut (flags t) 33554432 3072 := h.momentCut {3,4} {0,2} (1) (by decide +kernel)
include h in
private theorem c181 : Cut (flags t) 100663296 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c182 : Cut (flags t) 8704 134349824 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c183 : Cut (flags t) 33816576 17315135488 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include hn in
private theorem c184 : Cut (flags t) 101845600 2224928076830 := reject hn (by decide +kernel)
include hn in
private theorem c185 : Cut (flags t) 101845602 2224928076828 := reject hn (by decide +kernel)
include hn in
private theorem c186 : Cut (flags t) 101853280 2224928069150 := reject hn (by decide +kernel)
include h in
private theorem c187 : Cut (flags t) 1056768 134349824 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c188 : Cut (flags t) 528896 0 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c189 : Cut (flags t) 134228992 2207680303104 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c190 : Cut (flags t) 134880338 2224895042092 := reject hn (by decide +kernel)
include hn in
private theorem c191 : Cut (flags t) 134883952 2224895038478 := reject hn (by decide +kernel)
include hn in
private theorem c192 : Cut (flags t) 135009362 2224894913068 := reject hn (by decide +kernel)
include hn in
private theorem c193 : Cut (flags t) 135011394 2224894911036 := reject hn (by decide +kernel)
include hn in
private theorem c194 : Cut (flags t) 135011410 2224894911020 := reject hn (by decide +kernel)
include h in
private theorem c195 : Cut (flags t) 134226944 17213425664 := h.momentCut {1,3,6} {1} (1) (by decide +kernel)
include hn in
private theorem c196 : Cut (flags t) 135141442 2224894780988 := reject hn (by decide +kernel)
include hn in
private theorem c197 : Cut (flags t) 135141458 2224894780972 := reject hn (by decide +kernel)
include h in
private theorem c198 : Cut (flags t) 135142482 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c199 : Cut (flags t) 135144048 2224894778382 := reject hn (by decide +kernel)
include h in
private theorem c200 : Cut (flags t) 135144050 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c201 : Cut (flags t) 135145568 2224894776862 := reject hn (by decide +kernel)
include hn in
private theorem c202 : Cut (flags t) 135145570 2224894776860 := reject hn (by decide +kernel)
include h in
private theorem c203 : Cut (flags t) 135146082 0 := h.totalCut (by decide +kernel)
include h in
private theorem c204 : Cut (flags t) 135146096 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c205 : Cut (flags t) 136055904 2224893866526 := reject hn (by decide +kernel)
include hn in
private theorem c206 : Cut (flags t) 136055906 2224893866524 := reject hn (by decide +kernel)
include hn in
private theorem c207 : Cut (flags t) 136057938 2224893864492 := reject hn (by decide +kernel)
include h in
private theorem c208 : Cut (flags t) 136059970 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c209 : Cut (flags t) 167772160 1441792 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include hn in
private theorem c210 : Cut (flags t) 168433730 2224861488700 := reject hn (by decide +kernel)
include hn in
private theorem c211 : Cut (flags t) 168437856 2224861484574 := reject hn (by decide +kernel)
include hn in
private theorem c212 : Cut (flags t) 168437858 2224861484572 := reject hn (by decide +kernel)
include hn in
private theorem c213 : Cut (flags t) 168438368 2224861484062 := reject hn (by decide +kernel)
include h in
private theorem c214 : Cut (flags t) 168438370 0 := h.totalCut (by decide +kernel)
include h in
private theorem c215 : Cut (flags t) 168438372 0 := h.totalCut (by decide +kernel)
include h in
private theorem c216 : Cut (flags t) 528384 67240960 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include hn in
private theorem c217 : Cut (flags t) 168568928 2224861353502 := reject hn (by decide +kernel)
include hn in
private theorem c218 : Cut (flags t) 168568930 2224861353500 := reject hn (by decide +kernel)
include h in
private theorem c219 : Cut (flags t) 168569442 0 := h.totalCut (by decide +kernel)
include h in
private theorem c220 : Cut (flags t) 168569444 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c221 : Cut (flags t) 169617504 2224860304926 := reject hn (by decide +kernel)
include h in
private theorem c222 : Cut (flags t) 169617506 0 := h.totalCut (by decide +kernel)
include h in
private theorem c223 : Cut (flags t) 201326592 13312 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c224 : Cut (flags t) 201461362 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c225 : Cut (flags t) 201464402 2224828458028 := reject hn (by decide +kernel)
include hn in
private theorem c226 : Cut (flags t) 201468528 2224828453902 := reject hn (by decide +kernel)
include h in
private theorem c227 : Cut (flags t) 201326592 1703936 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c228 : Cut (flags t) 201721458 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c229 : Cut (flags t) 201726016 2224828196414 := reject hn (by decide +kernel)
include hn in
private theorem c230 : Cut (flags t) 201726018 2224828196412 := reject hn (by decide +kernel)
include h in
private theorem c231 : Cut (flags t) 264704 17180925952 := h.momentCut {1,2,4} {0} (1) (by decide +kernel)
include hn in
private theorem c232 : Cut (flags t) 201728624 2224828193806 := reject hn (by decide +kernel)
include h in
private theorem c233 : Cut (flags t) 201728626 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c234 : Cut (flags t) 201730144 2224828192286 := reject hn (by decide +kernel)
include h in
private theorem c235 : Cut (flags t) 8290 1573380 := h.momentCut {0,1,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c236 : Cut (flags t) 2066 8589938720 := h.momentCut {0,1,4} {0} (1) (by decide +kernel)
include h in
private theorem c237 : Cut (flags t) 201326592 104 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c238 : Cut (flags t) 201861716 2224828060714 := reject hn (by decide +kernel)
include hn in
private theorem c239 : Cut (flags t) 201861744 2224828060686 := reject hn (by decide +kernel)
include hn in
private theorem c240 : Cut (flags t) 202114642 2224827807788 := reject hn (by decide +kernel)
include hn in
private theorem c241 : Cut (flags t) 202116160 2224827806270 := reject hn (by decide +kernel)
include hn in
private theorem c242 : Cut (flags t) 202116162 2224827806268 := reject hn (by decide +kernel)
include hn in
private theorem c243 : Cut (flags t) 202119234 2224827803196 := reject hn (by decide +kernel)
include h in
private theorem c244 : Cut (flags t) 264210 33686536 := h.momentCut {0,1,2,4} ∅ (1) (by decide +kernel)
include h in
private theorem c245 : Cut (flags t) 201331712 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c246 : Cut (flags t) 202121810 2224827800620 := reject hn (by decide +kernel)
include hn in
private theorem c247 : Cut (flags t) 202121840 2224827800590 := reject hn (by decide +kernel)
include h in
private theorem c248 : Cut (flags t) 202121842 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c249 : Cut (flags t) 202123328 2224827799102 := reject hn (by decide +kernel)
include hn in
private theorem c250 : Cut (flags t) 202123344 2224827799086 := reject hn (by decide +kernel)
include hn in
private theorem c251 : Cut (flags t) 202123360 2224827799070 := reject hn (by decide +kernel)
include hn in
private theorem c252 : Cut (flags t) 202123362 2224827799068 := reject hn (by decide +kernel)
include h in
private theorem c253 : Cut (flags t) 202123842 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c254 : Cut (flags t) 202123844 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c255 : Cut (flags t) 202123888 0 := h.totalCut (by decide +kernel)
include h in
private theorem c256 : Cut (flags t) 201335808 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c257 : Cut (flags t) 68026368 0 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c258 : Cut (flags t) 202378864 2224827543566 := reject hn (by decide +kernel)
include h in
private theorem c259 : Cut (flags t) 2578 33686536 := h.momentCut {0,1,2,4} ∅ (1) (by decide +kernel)
include h in
private theorem c260 : Cut (flags t) 202506240 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c261 : Cut (flags t) 202638960 2224827283470 := reject hn (by decide +kernel)
include h in
private theorem c262 : Cut (flags t) 202638962 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c263 : Cut (flags t) 202643520 2224827278910 := reject hn (by decide +kernel)
include hn in
private theorem c264 : Cut (flags t) 202643522 2224827278908 := reject hn (by decide +kernel)
include h in
private theorem c265 : Cut (flags t) 202644034 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c266 : Cut (flags t) 202644036 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c267 : Cut (flags t) 202647648 2224827274782 := reject hn (by decide +kernel)
include hn in
private theorem c268 : Cut (flags t) 202647650 2224827274780 := reject hn (by decide +kernel)
include hn in
private theorem c269 : Cut (flags t) 203164736 2224826757694 := reject hn (by decide +kernel)
include hn in
private theorem c270 : Cut (flags t) 203164738 2224826757692 := reject hn (by decide +kernel)
include h in
private theorem c271 : Cut (flags t) 203167810 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c272 : Cut (flags t) 203171904 2224826750526 := reject hn (by decide +kernel)
include h in
private theorem c273 : Cut (flags t) 203171906 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c274 : Cut (flags t) 203171920 2224826750510 := reject hn (by decide +kernel)
include h in
private theorem c275 : Cut (flags t) 8704 17180133376 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c276 : Cut (flags t) 8590601296 2216439321134 := reject hn (by decide +kernel)
include h in
private theorem c277 : Cut (flags t) 8589934704 234881032 := h.momentCut {0,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c278 : Cut (flags t) 8590601812 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c279 : Cut (flags t) 8591119440 2216438802990 := reject hn (by decide +kernel)
include hn in
private theorem c280 : Cut (flags t) 8591119442 2216438802988 := reject hn (by decide +kernel)
include h in
private theorem c281 : Cut (flags t) 1049088 17180133376 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c282 : Cut (flags t) 8589940736 786944 := h.momentCut {1,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c283 : Cut (flags t) 8591122004 0 := h.totalCut (by decide +kernel)
include h in
private theorem c284 : Cut (flags t) 8591382098 0 := h.totalCut (by decide +kernel)
include h in
private theorem c285 : Cut (flags t) 8589940736 50 := h.momentCut {1,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c286 : Cut (flags t) 8589941760 2216337350656 := h.momentCut {1,3,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c287 : Cut (flags t) 8591387744 2216438534686 := reject hn (by decide +kernel)
include h in
private theorem c288 : Cut (flags t) 8591387746 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c289 : Cut (flags t) 8591643730 2216438278700 := reject hn (by decide +kernel)
include hn in
private theorem c290 : Cut (flags t) 8591649872 2216438272558 := reject hn (by decide +kernel)
include h in
private theorem c291 : Cut (flags t) 8590852096 0 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c292 : Cut (flags t) 8624671328 2216405251102 := reject hn (by decide +kernel)
include hn in
private theorem c293 : Cut (flags t) 8624671330 2216405251100 := reject hn (by decide +kernel)
include h in
private theorem c294 : Cut (flags t) 8623489024 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c295 : Cut (flags t) 8624679008 2216405243422 := reject hn (by decide +kernel)
include hn in
private theorem c296 : Cut (flags t) 8625203296 2216404719134 := reject hn (by decide +kernel)
include h in
private theorem c297 : Cut (flags t) 8657043456 917504 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c298 : Cut (flags t) 8657043456 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c299 : Cut (flags t) 8657185360 2216372737070 := reject hn (by decide +kernel)
include hn in
private theorem c300 : Cut (flags t) 8657185376 2216372737054 := reject hn (by decide +kernel)
include hn in
private theorem c301 : Cut (flags t) 8657185380 2216372737050 := reject hn (by decide +kernel)
include h in
private theorem c302 : Cut (flags t) 8657043504 0 := h.momentCut {0,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c303 : Cut (flags t) 8657186388 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c304 : Cut (flags t) 8657315408 2216372607022 := reject hn (by decide +kernel)
include h in
private theorem c305 : Cut (flags t) 8770 2199023783968 := h.momentCut {0,1,2,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c306 : Cut (flags t) 8657317456 2216372604974 := reject hn (by decide +kernel)
include h in
private theorem c307 : Cut (flags t) 8657317476 0 := h.totalCut (by decide +kernel)
include h in
private theorem c308 : Cut (flags t) 8657579604 0 := h.totalCut (by decide +kernel)
include h in
private theorem c309 : Cut (flags t) 8657579616 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c310 : Cut (flags t) 8657698816 0 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c311 : Cut (flags t) 8657829888 0 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c312 : Cut (flags t) 8658225744 2216371696686 := reject hn (by decide +kernel)
include hn in
private theorem c313 : Cut (flags t) 8658225746 2216371696684 := reject hn (by decide +kernel)
include hn in
private theorem c314 : Cut (flags t) 8658225760 2216371696670 := reject hn (by decide +kernel)
include hn in
private theorem c315 : Cut (flags t) 8658225762 2216371696668 := reject hn (by decide +kernel)
include h in
private theorem c316 : Cut (flags t) 8658226770 0 := h.totalCut (by decide +kernel)
include h in
private theorem c317 : Cut (flags t) 1056768 17180133376 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c318 : Cut (flags t) 1056768 70 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c319 : Cut (flags t) 8658233440 2216371688990 := reject hn (by decide +kernel)
include hn in
private theorem c320 : Cut (flags t) 8658234386 2216371688044 := reject hn (by decide +kernel)
include hn in
private theorem c321 : Cut (flags t) 8658234448 2216371687982 := reject hn (by decide +kernel)
include hn in
private theorem c322 : Cut (flags t) 8658355792 2216371566638 := reject hn (by decide +kernel)
include hn in
private theorem c323 : Cut (flags t) 8658355794 2216371566636 := reject hn (by decide +kernel)
include hn in
private theorem c324 : Cut (flags t) 8658357344 2216371565086 := reject hn (by decide +kernel)
include hn in
private theorem c325 : Cut (flags t) 8658357346 2216371565084 := reject hn (by decide +kernel)
include hn in
private theorem c326 : Cut (flags t) 8658357840 2216371564590 := reject hn (by decide +kernel)
include h in
private theorem c327 : Cut (flags t) 8658357842 0 := h.totalCut (by decide +kernel)
include h in
private theorem c328 : Cut (flags t) 8658357858 0 := h.totalCut (by decide +kernel)
include h in
private theorem c329 : Cut (flags t) 8658357860 0 := h.totalCut (by decide +kernel)
include h in
private theorem c330 : Cut (flags t) 67113984 655872 := h.momentCut {1,3,5} {2} (1) (by decide +kernel)
include hn in
private theorem c331 : Cut (flags t) 8658363410 2216371559020 := reject hn (by decide +kernel)
include hn in
private theorem c332 : Cut (flags t) 8658365458 2216371556972 := reject hn (by decide +kernel)
include hn in
private theorem c333 : Cut (flags t) 8658365520 2216371556910 := reject hn (by decide +kernel)
include hn in
private theorem c334 : Cut (flags t) 8658365536 2216371556894 := reject hn (by decide +kernel)
include h in
private theorem c335 : Cut (flags t) 8658365538 0 := h.totalCut (by decide +kernel)
include h in
private theorem c336 : Cut (flags t) 8657043456 7168 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c337 : Cut (flags t) 8658486866 0 := h.totalCut (by decide +kernel)
include h in
private theorem c338 : Cut (flags t) 8658487888 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c339 : Cut (flags t) 8658487906 0 := h.totalCut (by decide +kernel)
include h in
private theorem c340 : Cut (flags t) 8658489938 0 := h.totalCut (by decide +kernel)
include h in
private theorem c341 : Cut (flags t) 8657049600 2216337350656 := h.momentCut {1,3,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c342 : Cut (flags t) 8658494482 2216371427948 := reject hn (by decide +kernel)
include hn in
private theorem c343 : Cut (flags t) 8658495506 2216371426924 := reject hn (by decide +kernel)
include hn in
private theorem c344 : Cut (flags t) 8658495584 2216371426846 := reject hn (by decide +kernel)
include h in
private theorem c345 : Cut (flags t) 8657048576 2216337350656 := h.momentCut {1,3,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c346 : Cut (flags t) 8658627664 2216371294766 := reject hn (by decide +kernel)
include h in
private theorem c347 : Cut (flags t) 8658627680 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c348 : Cut (flags t) 8724156004 2216305766426 := reject hn (by decide +kernel)
include h in
private theorem c349 : Cut (flags t) 518 0 := h.momentCut {0,1,2} {1} (1) (by decide +kernel)
include hn in
private theorem c350 : Cut (flags t) 8724158036 2216305764394 := reject hn (by decide +kernel)
include h in
private theorem c351 : Cut (flags t) 8589941248 2216204181504 := h.momentCut {1,2,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c352 : Cut (flags t) 134227456 2199090892800 := h.momentCut {1,2,3,6} ∅ (1) (by decide +kernel)
include h in
private theorem c353 : Cut (flags t) 8589934640 786436 := h.momentCut {0,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c354 : Cut (flags t) 8724286048 2216305636382 := reject hn (by decide +kernel)
include hn in
private theorem c355 : Cut (flags t) 8724286050 2216305636380 := reject hn (by decide +kernel)
include hn in
private theorem c356 : Cut (flags t) 8724288082 2216305634348 := reject hn (by decide +kernel)
include h in
private theorem c357 : Cut (flags t) 132608 33818624 := h.momentCut {1,2,3} {1} (1) (by decide +kernel)
include hn in
private theorem c358 : Cut (flags t) 8724294240 2216305628190 := reject hn (by decide +kernel)
include hn in
private theorem c359 : Cut (flags t) 8724294242 2216305628188 := reject hn (by decide +kernel)
include hn in
private theorem c360 : Cut (flags t) 8724294244 2216305628186 := reject hn (by decide +kernel)
include h in
private theorem c361 : Cut (flags t) 8589934640 6146 := h.momentCut {0,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c362 : Cut (flags t) 8590196784 100794376 := h.momentCut {0,2,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c363 : Cut (flags t) 8724420178 2216305502252 := reject hn (by decide +kernel)
include hn in
private theorem c364 : Cut (flags t) 8724546144 2216305376286 := reject hn (by decide +kernel)
include hn in
private theorem c365 : Cut (flags t) 8724546146 2216305376284 := reject hn (by decide +kernel)
include h in
private theorem c366 : Cut (flags t) 8724546162 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c367 : Cut (flags t) 393216 3584 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include hn in
private theorem c368 : Cut (flags t) 8724550210 2216305372220 := reject hn (by decide +kernel)
include hn in
private theorem c369 : Cut (flags t) 8724550226 2216305372204 := reject hn (by decide +kernel)
include h in
private theorem c370 : Cut (flags t) 8724551250 0 := h.totalCut (by decide +kernel)
include h in
private theorem c371 : Cut (flags t) 8589940736 100664320 := h.momentCut {1,4,5} {1} (1) (by decide +kernel)
include h in
private theorem c372 : Cut (flags t) 8590202880 2216204181504 := h.momentCut {1,2,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c373 : Cut (flags t) 8724554336 2216305368094 := reject hn (by decide +kernel)
include h in
private theorem c374 : Cut (flags t) 8258 17179871248 := h.momentCut {0,1,6} {1} (1) (by decide +kernel)
include hn in
private theorem c375 : Cut (flags t) 8724555872 2216305366558 := reject hn (by decide +kernel)
include h in
private theorem c376 : Cut (flags t) 8724556386 0 := h.totalCut (by decide +kernel)
include h in
private theorem c377 : Cut (flags t) 8724556400 0 := h.totalCut (by decide +kernel)
include h in
private theorem c378 : Cut (flags t) 134358016 2199090892800 := h.momentCut {1,2,3,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c379 : Cut (flags t) 8724678226 2216305244204 := reject hn (by decide +kernel)
include hn in
private theorem c380 : Cut (flags t) 8724680258 2216305242172 := reject hn (by decide +kernel)
include hn in
private theorem c381 : Cut (flags t) 8724680260 2216305242170 := reject hn (by decide +kernel)
include hn in
private theorem c382 : Cut (flags t) 8724680274 2216305242156 := reject hn (by decide +kernel)
include h in
private theorem c383 : Cut (flags t) 134226944 74 := h.momentCut {1,3,6} {2} (1) (by decide +kernel)
include h in
private theorem c384 : Cut (flags t) 8724688452 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c385 : Cut (flags t) 8724688480 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c386 : Cut (flags t) 8724808274 2216305114156 := reject hn (by decide +kernel)
include hn in
private theorem c387 : Cut (flags t) 8724809792 2216305112638 := reject hn (by decide +kernel)
include hn in
private theorem c388 : Cut (flags t) 8724809794 2216305112636 := reject hn (by decide +kernel)
include hn in
private theorem c389 : Cut (flags t) 8724810306 2216305112124 := reject hn (by decide +kernel)
include hn in
private theorem c390 : Cut (flags t) 8724810308 2216305112122 := reject hn (by decide +kernel)
include hn in
private theorem c391 : Cut (flags t) 8724810322 2216305112108 := reject hn (by decide +kernel)
include h in
private theorem c392 : Cut (flags t) 8724811346 0 := h.totalCut (by decide +kernel)
include h in
private theorem c393 : Cut (flags t) 8724814930 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c394 : Cut (flags t) 8724815888 2216305106542 := reject hn (by decide +kernel)
include hn in
private theorem c395 : Cut (flags t) 8724815890 2216305106540 := reject hn (by decide +kernel)
include hn in
private theorem c396 : Cut (flags t) 8724817922 2216305104508 := reject hn (by decide +kernel)
include hn in
private theorem c397 : Cut (flags t) 8724817936 2216305104494 := reject hn (by decide +kernel)
include hn in
private theorem c398 : Cut (flags t) 8724817984 2216305104446 := reject hn (by decide +kernel)
include hn in
private theorem c399 : Cut (flags t) 8724818000 2216305104430 := reject hn (by decide +kernel)
include hn in
private theorem c400 : Cut (flags t) 8724818016 2216305104414 := reject hn (by decide +kernel)
include hn in
private theorem c401 : Cut (flags t) 8724818018 2216305104412 := reject hn (by decide +kernel)
include hn in
private theorem c402 : Cut (flags t) 8724818434 2216305103996 := reject hn (by decide +kernel)
include hn in
private theorem c403 : Cut (flags t) 8724818436 2216305103994 := reject hn (by decide +kernel)
include hn in
private theorem c404 : Cut (flags t) 8724818450 2216305103980 := reject hn (by decide +kernel)
include h in
private theorem c405 : Cut (flags t) 20 17180917824 := h.momentCut {0,2,4} {0} (1) (by decide +kernel)
include h in
private theorem c406 : Cut (flags t) 8724818498 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c407 : Cut (flags t) 8724818500 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c408 : Cut (flags t) 8724818528 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c409 : Cut (flags t) 8724818962 2216305103468 := reject hn (by decide +kernel)
include hn in
private theorem c410 : Cut (flags t) 8724819024 2216305103406 := reject hn (by decide +kernel)
include h in
private theorem c411 : Cut (flags t) 8724819056 0 := h.totalCut (by decide +kernel)
include h in
private theorem c412 : Cut (flags t) 8590721024 100794368 := h.momentCut {2,4,5} {1} (1) (by decide +kernel)
include hn in
private theorem c413 : Cut (flags t) 8725204576 2216304717854 := reject hn (by decide +kernel)
include h in
private theorem c414 : Cut (flags t) 135269954 0 := h.momentCut {0,2,3,4} ∅ (1) (by decide +kernel)
include h in
private theorem c415 : Cut (flags t) 1048644 17180131344 := h.momentCut {0,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c416 : Cut (flags t) 8725208660 0 := h.totalCut (by decide +kernel)
include h in
private theorem c417 : Cut (flags t) 135397376 17213685760 := h.momentCut {2,3,6} {1} (1) (by decide +kernel)
include hn in
private theorem c418 : Cut (flags t) 8725466208 2216304456222 := reject hn (by decide +kernel)
include hn in
private theorem c419 : Cut (flags t) 8725466210 2216304456220 := reject hn (by decide +kernel)
include h in
private theorem c420 : Cut (flags t) 8725466724 0 := h.totalCut (by decide +kernel)
include h in
private theorem c421 : Cut (flags t) 262160 2562 := h.momentCut {0,2,4} {0} (1) (by decide +kernel)
include hn in
private theorem c422 : Cut (flags t) 8725468242 2216304454188 := reject hn (by decide +kernel)
include h in
private theorem c423 : Cut (flags t) 8725468754 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c424 : Cut (flags t) 8725470274 2216304452156 := reject hn (by decide +kernel)
include hn in
private theorem c425 : Cut (flags t) 8725470288 2216304452142 := reject hn (by decide +kernel)
include h in
private theorem c426 : Cut (flags t) 8725470290 0 := h.totalCut (by decide +kernel)
include h in
private theorem c427 : Cut (flags t) 135275520 2199090892800 := h.momentCut {1,2,3,6} ∅ (1) (by decide +kernel)
include h in
private theorem c428 : Cut (flags t) 135659520 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c429 : Cut (flags t) 8725728320 2216304194110 := reject hn (by decide +kernel)
include hn in
private theorem c430 : Cut (flags t) 8725728322 2216304194108 := reject hn (by decide +kernel)
include hn in
private theorem c431 : Cut (flags t) 8725728352 2216304194078 := reject hn (by decide +kernel)
include hn in
private theorem c432 : Cut (flags t) 8725728354 2216304194076 := reject hn (by decide +kernel)
include hn in
private theorem c433 : Cut (flags t) 8725730386 2216304192044 := reject hn (by decide +kernel)
include h in
private theorem c434 : Cut (flags t) 8725732418 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c435 : Cut (flags t) 8725736512 2216304185918 := reject hn (by decide +kernel)
include hn in
private theorem c436 : Cut (flags t) 8725736528 2216304185902 := reject hn (by decide +kernel)
include h in
private theorem c437 : Cut (flags t) 8725736544 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c438 : Cut (flags t) 8757840480 2216272081950 := reject hn (by decide +kernel)
include hn in
private theorem c439 : Cut (flags t) 8757840482 2216272081948 := reject hn (by decide +kernel)
include hn in
private theorem c440 : Cut (flags t) 8757848672 2216272073758 := reject hn (by decide +kernel)
include h in
private theorem c441 : Cut (flags t) 8757848674 0 := h.totalCut (by decide +kernel)
include h in
private theorem c442 : Cut (flags t) 8757848676 0 := h.totalCut (by decide +kernel)
include h in
private theorem c443 : Cut (flags t) 8757979746 0 := h.totalCut (by decide +kernel)
include h in
private theorem c444 : Cut (flags t) 8757979748 0 := h.totalCut (by decide +kernel)
include h in
private theorem c445 : Cut (flags t) 8758372448 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c446 : Cut (flags t) 8758503520 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c447 : Cut (flags t) 8623489024 917504 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c448 : Cut (flags t) 168951808 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c449 : Cut (flags t) 8759020130 0 := h.totalCut (by decide +kernel)
include h in
private theorem c450 : Cut (flags t) 8759027808 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c451 : Cut (flags t) 8759289952 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c452 : Cut (flags t) 8791395922 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c453 : Cut (flags t) 8791396946 2216238525484 := reject hn (by decide +kernel)
include hn in
private theorem c454 : Cut (flags t) 8791403088 2216238519342 := reject hn (by decide +kernel)
include hn in
private theorem c455 : Cut (flags t) 8791403104 2216238519326 := reject hn (by decide +kernel)
include h in
private theorem c456 : Cut (flags t) 8791403106 0 := h.totalCut (by decide +kernel)
include h in
private theorem c457 : Cut (flags t) 8791403108 0 := h.totalCut (by decide +kernel)
include h in
private theorem c458 : Cut (flags t) 8791656018 0 := h.totalCut (by decide +kernel)
include h in
private theorem c459 : Cut (flags t) 8791659090 0 := h.totalCut (by decide +kernel)
include h in
private theorem c460 : Cut (flags t) 8791664736 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c461 : Cut (flags t) 8791665232 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c462 : Cut (flags t) 8791787090 2216238135340 := reject hn (by decide +kernel)
include h in
private theorem c463 : Cut (flags t) 8791789138 0 := h.totalCut (by decide +kernel)
include h in
private theorem c464 : Cut (flags t) 8791796308 0 := h.totalCut (by decide +kernel)
include h in
private theorem c465 : Cut (flags t) 8791796320 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c466 : Cut (flags t) 8792573520 2216237348910 := reject hn (by decide +kernel)
include h in
private theorem c467 : Cut (flags t) 8792573522 0 := h.totalCut (by decide +kernel)
include h in
private theorem c468 : Cut (flags t) 8792575072 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c469 : Cut (flags t) 8792575568 0 := h.totalCut (by decide +kernel)
include h in
private theorem c470 : Cut (flags t) 8792576594 0 := h.totalCut (by decide +kernel)
include h in
private theorem c471 : Cut (flags t) 8792578128 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c472 : Cut (flags t) 8792582224 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c473 : Cut (flags t) 8792582240 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c474 : Cut (flags t) 8792844368 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c475 : Cut (flags t) 924672 60 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c476 : Cut (flags t) 17179880448 2207680303104 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c477 : Cut (flags t) 17181704192 0 := h.momentCut {2,4,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c478 : Cut (flags t) 17214085186 2207815837244 := reject hn (by decide +kernel)
include h in
private theorem c479 : Cut (flags t) 17179879424 1311232 := h.momentCut {1,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c480 : Cut (flags t) 17213433856 2207680303104 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c481 : Cut (flags t) 17215133762 2207814788668 := reject hn (by decide +kernel)
include h in
private theorem c482 : Cut (flags t) 4608 8590198784 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include hn in
private theorem c483 : Cut (flags t) 17247115842 2207782806588 := reject hn (by decide +kernel)
include hn in
private theorem c484 : Cut (flags t) 17247115844 2207782806586 := reject hn (by decide +kernel)
include h in
private theorem c485 : Cut (flags t) 17179869264 1310724 := h.momentCut {0,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c486 : Cut (flags t) 17179879424 167773184 := h.momentCut {1,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c487 : Cut (flags t) 17180131408 167903240 := h.momentCut {0,2,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c488 : Cut (flags t) 17247377472 2207782544958 := reject hn (by decide +kernel)
include hn in
private theorem c489 : Cut (flags t) 17247377474 2207782544956 := reject hn (by decide +kernel)
include hn in
private theorem c490 : Cut (flags t) 17247377986 2207782544444 := reject hn (by decide +kernel)
include hn in
private theorem c491 : Cut (flags t) 17247380080 2207782542350 := reject hn (by decide +kernel)
include h in
private theorem c492 : Cut (flags t) 67511922 0 := h.totalCut (by decide +kernel)
include h in
private theorem c493 : Cut (flags t) 524800 8590198784 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include hn in
private theorem c494 : Cut (flags t) 17247514132 2207782408298 := reject hn (by decide +kernel)
include hn in
private theorem c495 : Cut (flags t) 17247767616 2207782154814 := reject hn (by decide +kernel)
include hn in
private theorem c496 : Cut (flags t) 17247767618 2207782154812 := reject hn (by decide +kernel)
include hn in
private theorem c497 : Cut (flags t) 17247768130 2207782154300 := reject hn (by decide +kernel)
include hn in
private theorem c498 : Cut (flags t) 17247768132 2207782154298 := reject hn (by decide +kernel)
include h in
private theorem c499 : Cut (flags t) 67638272 2199158530048 := h.momentCut {1,2,3,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c500 : Cut (flags t) 17247773714 2207782148716 := reject hn (by decide +kernel)
include hn in
private theorem c501 : Cut (flags t) 17247774226 2207782148204 := reject hn (by decide +kernel)
include h in
private theorem c502 : Cut (flags t) 262164 0 := h.momentCut {0,2,4} {0} (1) (by decide +kernel)
include hn in
private theorem c503 : Cut (flags t) 17247775746 2207782146684 := reject hn (by decide +kernel)
include hn in
private theorem c504 : Cut (flags t) 17247775760 2207782146670 := reject hn (by decide +kernel)
include hn in
private theorem c505 : Cut (flags t) 17247775808 2207782146622 := reject hn (by decide +kernel)
include hn in
private theorem c506 : Cut (flags t) 17247775840 2207782146590 := reject hn (by decide +kernel)
include h in
private theorem c507 : Cut (flags t) 17247776260 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c508 : Cut (flags t) 17179869264 10242 := h.momentCut {0,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c509 : Cut (flags t) 17180917840 167903240 := h.momentCut {0,2,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c510 : Cut (flags t) 17248158322 2207781764108 := reject hn (by decide +kernel)
include hn in
private theorem c511 : Cut (flags t) 17248160352 2207781762078 := reject hn (by decide +kernel)
include hn in
private theorem c512 : Cut (flags t) 17248160354 2207781762076 := reject hn (by decide +kernel)
include hn in
private theorem c513 : Cut (flags t) 17248160368 2207781762062 := reject hn (by decide +kernel)
include hn in
private theorem c514 : Cut (flags t) 17248163904 2207781758526 := reject hn (by decide +kernel)
include hn in
private theorem c515 : Cut (flags t) 17248163906 2207781758524 := reject hn (by decide +kernel)
include h in
private theorem c516 : Cut (flags t) 17179869264 2207613190176 := h.momentCut {0,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c517 : Cut (flags t) 17248164418 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c518 : Cut (flags t) 17248164420 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c519 : Cut (flags t) 17181179904 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c520 : Cut (flags t) 17181310976 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c521 : Cut (flags t) 17179879936 2207613718528 := h.momentCut {1,2,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c522 : Cut (flags t) 17281198688 0 := h.totalCut (by decide +kernel)
include h in
private theorem c523 : Cut (flags t) 17281329248 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c524 : Cut (flags t) 17281714784 2207748207646 := reject hn (by decide +kernel)
include h in
private theorem c525 : Cut (flags t) 17281714786 0 := h.totalCut (by decide +kernel)
include h in
private theorem c526 : Cut (flags t) 17281722464 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c527 : Cut (flags t) 17314748482 2207715173948 := reject hn (by decide +kernel)
include h in
private theorem c528 : Cut (flags t) 17314753120 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c529 : Cut (flags t) 17314090050 8657043488 := h.momentCut {0,3,4} ∅ (1) (by decide +kernel)
include h in
private theorem c530 : Cut (flags t) 17314883184 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c531 : Cut (flags t) 17315010626 2207714911804 := reject hn (by decide +kernel)
include h in
private theorem c532 : Cut (flags t) 17315013216 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c533 : Cut (flags t) 17314097152 2207680303104 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c534 : Cut (flags t) 17315662944 2207714259486 := reject hn (by decide +kernel)
include h in
private theorem c535 : Cut (flags t) 17315138626 0 := h.momentCut {0,2,3,4} ∅ (1) (by decide +kernel)
include hn in
private theorem c536 : Cut (flags t) 17381333570 2207648588860 := reject hn (by decide +kernel)
include hn in
private theorem c537 : Cut (flags t) 17381333572 2207648588858 := reject hn (by decide +kernel)
include hn in
private theorem c538 : Cut (flags t) 17381595200 2207648327230 := reject hn (by decide +kernel)
include hn in
private theorem c539 : Cut (flags t) 17381595202 2207648327228 := reject hn (by decide +kernel)
include h in
private theorem c540 : Cut (flags t) 17381595714 0 := h.totalCut (by decide +kernel)
include h in
private theorem c541 : Cut (flags t) 17381597808 0 := h.totalCut (by decide +kernel)
include h in
private theorem c542 : Cut (flags t) 17381599328 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c543 : Cut (flags t) 17381985344 2207647937086 := reject hn (by decide +kernel)
include hn in
private theorem c544 : Cut (flags t) 17381985346 2207647937084 := reject hn (by decide +kernel)
include h in
private theorem c545 : Cut (flags t) 17381985858 0 := h.totalCut (by decide +kernel)
include h in
private theorem c546 : Cut (flags t) 17381985860 0 := h.totalCut (by decide +kernel)
include h in
private theorem c547 : Cut (flags t) 17314086912 11264 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include hn in
private theorem c548 : Cut (flags t) 17381988418 2207647934012 := reject hn (by decide +kernel)
include hn in
private theorem c549 : Cut (flags t) 17381990464 2207647931966 := reject hn (by decide +kernel)
include hn in
private theorem c550 : Cut (flags t) 17381990496 2207647931934 := reject hn (by decide +kernel)
include hn in
private theorem c551 : Cut (flags t) 17381990498 2207647931932 := reject hn (by decide +kernel)
include h in
private theorem c552 : Cut (flags t) 17381990978 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c553 : Cut (flags t) 17381990980 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c554 : Cut (flags t) 17381991008 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c555 : Cut (flags t) 17381992512 2207647929918 := reject hn (by decide +kernel)
include h in
private theorem c556 : Cut (flags t) 17381992544 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c557 : Cut (flags t) 17382246002 0 := h.totalCut (by decide +kernel)
include h in
private theorem c558 : Cut (flags t) 17382251074 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c559 : Cut (flags t) 17382251076 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c560 : Cut (flags t) 17315397632 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c561 : Cut (flags t) 17382774850 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c562 : Cut (flags t) 17315143744 0 := h.momentCut {0,1,2,3,4,6} ∅ (2) (by decide +kernel)
include h in
private theorem c563 : Cut (flags t) 25770202706 0 := h.totalCut (by decide +kernel)
include h in
private theorem c564 : Cut (flags t) 25769809920 0 := h.momentCut {1,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c565 : Cut (flags t) 25769814016 0 := h.momentCut {1,4,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c566 : Cut (flags t) 25770468368 2199259454062 := reject hn (by decide +kernel)
include hn in
private theorem c567 : Cut (flags t) 25770468370 2199259454060 := reject hn (by decide +kernel)
include h in
private theorem c568 : Cut (flags t) 25769803856 234881032 := h.momentCut {0,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c569 : Cut (flags t) 8704 70 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c570 : Cut (flags t) 25837184530 2199192737900 := reject hn (by decide +kernel)
include h in
private theorem c571 : Cut (flags t) 25837307474 0 := h.totalCut (by decide +kernel)
include h in
private theorem c572 : Cut (flags t) 25837308496 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c573 : Cut (flags t) 25837310546 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c574 : Cut (flags t) 25837315090 2199192607340 := reject hn (by decide +kernel)
include h in
private theorem c575 : Cut (flags t) 25837315602 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c576 : Cut (flags t) 25837446674 2199192475756 := reject hn (by decide +kernel)
include hn in
private theorem c577 : Cut (flags t) 25837446676 2199192475754 := reject hn (by decide +kernel)
include h in
private theorem c578 : Cut (flags t) 1049088 70 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c579 : Cut (flags t) 25838094866 2199191827564 := reject hn (by decide +kernel)
include hn in
private theorem c580 : Cut (flags t) 25838094928 2199191827502 := reject hn (by decide +kernel)
include hn in
private theorem c581 : Cut (flags t) 25838094944 2199191827486 := reject hn (by decide +kernel)
include h in
private theorem c582 : Cut (flags t) 25838094946 0 := h.totalCut (by decide +kernel)
include h in
private theorem c583 : Cut (flags t) 25838095890 0 := h.totalCut (by decide +kernel)
include h in
private theorem c584 : Cut (flags t) 25838096978 0 := h.totalCut (by decide +kernel)
include h in
private theorem c585 : Cut (flags t) 25838097490 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c586 : Cut (flags t) 25838101522 2199191820908 := reject hn (by decide +kernel)
include h in
private theorem c587 : Cut (flags t) 25769803776 1835008 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c588 : Cut (flags t) 25904287330 0 := h.totalCut (by decide +kernel)
include h in
private theorem c589 : Cut (flags t) 25904289362 0 := h.totalCut (by decide +kernel)
include h in
private theorem c590 : Cut (flags t) 25904417378 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c591 : Cut (flags t) 25904423520 2199125498910 := reject hn (by decide +kernel)
include h in
private theorem c592 : Cut (flags t) 25904423522 0 := h.totalCut (by decide +kernel)
include h in
private theorem c593 : Cut (flags t) 17314086912 1441792 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include hn in
private theorem c594 : Cut (flags t) 25904678976 2199125243454 := reject hn (by decide +kernel)
include hn in
private theorem c595 : Cut (flags t) 25904678978 2199125243452 := reject hn (by decide +kernel)
include hn in
private theorem c596 : Cut (flags t) 25904679490 2199125242940 := reject hn (by decide +kernel)
include hn in
private theorem c597 : Cut (flags t) 25904679492 2199125242938 := reject hn (by decide +kernel)
include hn in
private theorem c598 : Cut (flags t) 25904685072 2199125237358 := reject hn (by decide +kernel)
include hn in
private theorem c599 : Cut (flags t) 25904685074 2199125237356 := reject hn (by decide +kernel)
include hn in
private theorem c600 : Cut (flags t) 25904685586 2199125236844 := reject hn (by decide +kernel)
include hn in
private theorem c601 : Cut (flags t) 25904685588 2199125236842 := reject hn (by decide +kernel)
include hn in
private theorem c602 : Cut (flags t) 25904686098 2199125236332 := reject hn (by decide +kernel)
include h in
private theorem c603 : Cut (flags t) 17315139136 0 := h.momentCut {0,2,3,4} ∅ (1) (by decide +kernel)
include h in
private theorem c604 : Cut (flags t) 25905075794 0 := h.totalCut (by decide +kernel)
include h in
private theorem c605 : Cut (flags t) 17315266560 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c606 : Cut (flags t) 25905597504 2199124324926 := reject hn (by decide +kernel)
include h in
private theorem c607 : Cut (flags t) 25905599570 0 := h.totalCut (by decide +kernel)
include h in
private theorem c608 : Cut (flags t) 2199023263744 0 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c609 : Cut (flags t) 2199023259648 0 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c610 : Cut (flags t) 2199090364416 13312 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c611 : Cut (flags t) 2199091152466 25938769964 := reject hn (by decide +kernel)
include hn in
private theorem c612 : Cut (flags t) 2199091153984 25938768446 := reject hn (by decide +kernel)
include hn in
private theorem c613 : Cut (flags t) 2199091153986 25938768444 := reject hn (by decide +kernel)
include h in
private theorem c614 : Cut (flags t) 2199024304128 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c615 : Cut (flags t) 2199023255552 96 := h.momentCut {5,6} {1,2} (1) (by decide +kernel)
include hn in
private theorem c616 : Cut (flags t) 2199091678272 25938244158 := reject hn (by decide +kernel)
include hn in
private theorem c617 : Cut (flags t) 2199091678274 25938244156 := reject hn (by decide +kernel)
include hn in
private theorem c618 : Cut (flags t) 2199158261330 25871661100 := reject hn (by decide +kernel)
include hn in
private theorem c619 : Cut (flags t) 2199158262848 25871659582 := reject hn (by decide +kernel)
include hn in
private theorem c620 : Cut (flags t) 2199158262850 25871659580 := reject hn (by decide +kernel)
include h in
private theorem c621 : Cut (flags t) 2199157473280 13312 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c622 : Cut (flags t) 2199158392402 0 := h.totalCut (by decide +kernel)
include h in
private theorem c623 : Cut (flags t) 2207613190144 1835008 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c624 : Cut (flags t) 2207613849170 0 := h.totalCut (by decide +kernel)
include h in
private theorem c625 : Cut (flags t) 2207614373458 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c626 : Cut (flags t) 2207614635072 17415287358 := reject hn (by decide +kernel)
include hn in
private theorem c627 : Cut (flags t) 2207614635074 17415287356 := reject hn (by decide +kernel)
include h in
private theorem c628 : Cut (flags t) 2207613190144 14336 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c629 : Cut (flags t) 2207747804224 17282118206 := reject hn (by decide +kernel)
include hn in
private theorem c630 : Cut (flags t) 2207747804226 17282118204 := reject hn (by decide +kernel)
include h in
private theorem c631 : Cut (flags t) 2207747935810 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c632 : Cut (flags t) 2207747935812 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c633 : Cut (flags t) 2207748460096 17281462334 := reject hn (by decide +kernel)
include hn in
private theorem c634 : Cut (flags t) 2207748460112 17281462318 := reject hn (by decide +kernel)
include hn in
private theorem c635 : Cut (flags t) 2207748721728 17281200702 := reject hn (by decide +kernel)
include hn in
private theorem c636 : Cut (flags t) 2207748721730 17281200700 := reject hn (by decide +kernel)
include h in
private theorem c637 : Cut (flags t) 2207748722244 0 := h.totalCut (by decide +kernel)
include h in
private theorem c638 : Cut (flags t) 2207748722256 0 := h.totalCut (by decide +kernel)
include h in
private theorem c639 : Cut (flags t) 2216204043858 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c640 : Cut (flags t) 2216204045376 8825877054 := reject hn (by decide +kernel)
include hn in
private theorem c641 : Cut (flags t) 2216204045378 8825877052 := reject hn (by decide +kernel)
include hn in
private theorem c642 : Cut (flags t) 2216237336640 8792585790 := reject hn (by decide +kernel)
include hn in
private theorem c643 : Cut (flags t) 2216237336642 8792585788 := reject hn (by decide +kernel)
include hn in
private theorem c644 : Cut (flags t) 2216237337154 8792585276 := reject hn (by decide +kernel)
include hn in
private theorem c645 : Cut (flags t) 2216237337156 8792585274 := reject hn (by decide +kernel)
include hn in
private theorem c646 : Cut (flags t) 2216271023168 8758899262 := reject hn (by decide +kernel)
include hn in
private theorem c647 : Cut (flags t) 2216271023170 8758899260 := reject hn (by decide +kernel)
include h in
private theorem c648 : Cut (flags t) 2216271023682 0 := h.totalCut (by decide +kernel)
include h in
private theorem c649 : Cut (flags t) 2216271023684 0 := h.totalCut (by decide +kernel)
include h st in
private theorem c650 : Cut (flags t) 33555456 0 := propagate (add 4 (c116 h) (add 11 (c46 h) (add 3 (c68 h st) (add 0 (c69 h st) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c651 : Cut (flags t) 1024 2064 := propagate (add 3 (c68 h st) (add 0 (c69 h st) (nil (flags t)))) (by decide +kernel)
include h in
private theorem c652 : Cut (flags t) 17181179904 167772160 := propagate (add 17 (c519 h) (add 0 (c520 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c653 : Cut (flags t) 2199023255552 64 := propagate (add 5 (c60 h st) (add 0 (c615 h) (nil (flags t)))) (by decide +kernel)
include h in
private theorem c654 : Cut (flags t) 17180917840 167903232 := propagate (add 3 (c102 h) (add 0 (c509 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c655 : Cut (flags t) 17248027712 8724283392 := propagate (add 25 (c650 h st) (add 18 (c652 h) (add 4 (c654 h) (add 3 (c68 h st) (add 11 (c14 h) (add 0 (c73 h st) (nil (flags t)))))))) (by decide +kernel)
include h st in
private theorem c656 : Cut (flags t) 132096 8590196752 := propagate (add 25 (c650 h st) (add 3 (c68 h st) (add 11 (c14 h) (add 0 (c70 h st) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c657 : Cut (flags t) 2216271282176 0 := propagate (add 12 (c609 h) (add 13 (c608 h) (add 10 (c610 h) (add 25 (c650 h st) (add 33 (c59 h) (add 27 (c29 h) (add 6 (c653 h st) (add 5 (c56 h) (add 18 (c652 h) (add 17 (c655 h st) (add 4 (c656 h st) (add 9 (c77 h st) (add 2 (c78 h st) (add 3 (c102 h) (add 11 (c357 h) (add 1 (c105 h) (add 0 (c236 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c658 : Cut (flags t) 2216270364688 0 := propagate (add 20 (c657 h st) (add 12 (c609 h) (add 13 (c608 h) (add 10 (c610 h) (add 33 (c59 h) (add 6 (c653 h st) (add 5 (c56 h) (add 9 (c77 h st) (add 2 (c78 h st) (add 18 (c485 h) (add 19 (c40 h) (add 0 (c160 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c659 : Cut (flags t) 2216270364672 0 := propagate (add 12 (c609 h) (add 13 (c608 h) (add 10 (c610 h) (add 33 (c59 h) (add 4 (c658 h st) (add 3 (c68 h st) (add 11 (c651 h st) (add 18 (c656 h st) (add 0 (c72 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st in
private theorem c660 : Cut (flags t) 2216270234112 16 := propagate (add 3 (c68 h st) (add 17 (c659 h st) (add 12 (c609 h) (add 13 (c608 h) (add 10 (c610 h) (add 33 (c59 h) (add 11 (c651 h st) (add 18 (c73 h st) (add 6 (c653 h st) (add 5 (c56 h) (add 19 (c124 h) (add 1 (c648 h) (add 2 (c125 h) (add 0 (c649 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include hn in
private theorem c661 : Cut (flags t) 2216271023168 8758899260 := propagate (add 1 (c646 hn) (add 0 (c647 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c662 : Cut (flags t) 2216270233600 16 := propagate (add 17 (c659 h st) (add 20 (c657 h st) (add 12 (c609 h) (add 13 (c608 h) (add 10 (c610 h) (add 25 (c650 h st) (add 33 (c59 h) (add 27 (c29 h) (add 6 (c653 h st) (add 5 (c56 h) (add 3 (c68 h st) (add 11 (c651 h st) (add 18 (c73 h st) (add 9 (c660 h st) (add 2 (c76 h st) (add 19 (c3 h) (add 0 (c661 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c663 : Cut (flags t) 2216270233600 0 := propagate (add 27 (c29 h) (add 6 (c653 h st) (add 12 (c609 h) (add 13 (c608 h) (add 10 (c610 h) (add 25 (c650 h st) (add 20 (c657 h st) (add 17 (c659 h st) (add 4 (c662 h st hn) (add 2 (c78 h st) (add 3 (c102 h) (add 18 (c487 h) (add 0 (c485 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c664 : Cut (flags t) 2216203124752 0 := propagate (add 12 (c609 h) (add 26 (c663 h st hn) (add 33 (c59 h) (add 6 (c653 h st) (add 5 (c56 h) (add 19 (c19 h) (add 20 (c57 h) (add 27 (c29 h) (add 13 (c608 h) (add 9 (c77 h st) (add 2 (c78 h st) (add 3 (c102 h) (add 25 (c116 h) (add 18 (c485 h) (add 1 (c125 h) (add 10 (c11 h) (add 17 (c12 h) (add 0 (c639 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include hn in
private theorem c665 : Cut (flags t) 2216204045376 8825877052 := propagate (add 1 (c640 hn) (add 0 (c641 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c666 : Cut (flags t) 2216203125760 0 := propagate (add 4 (c664 h st hn) (add 3 (c68 h st) (add 12 (c609 h) (add 26 (c663 h st hn) (add 33 (c59 h) (add 6 (c653 h st) (add 5 (c56 h) (add 19 (c19 h) (add 20 (c57 h) (add 27 (c29 h) (add 13 (c608 h) (add 25 (c650 h st) (add 11 (c651 h st) (add 17 (c12 h) (add 18 (c70 h st) (add 9 (c35 h) (add 2 (c6 h) (add 0 (c665 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include hn in
private theorem c667 : Cut (flags t) 2216237336640 8792585788 := propagate (add 1 (c642 hn) (add 0 (c643 hn) (nil (flags t)))) (by decide +kernel)
include h hn in
private theorem c668 : Cut (flags t) 2216237337152 8792585276 := propagate (add 1 (c644 hn) (add 0 (c125 h) (nil (flags t)))) (by decide +kernel)
include h hn in
private theorem c669 : Cut (flags t) 2216237336640 8792585276 := propagate (add 9 (c667 hn) (add 0 (c668 h hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c670 : Cut (flags t) 2216237336640 8792585272 := propagate (add 2 (c669 h hn) (add 9 (c76 h st) (add 1 (c349 h) (add 0 (c645 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c671 : Cut (flags t) 2216203124736 0 := propagate (add 6 (c653 h st) (add 5 (c56 h) (add 12 (c609 h) (add 13 (c608 h) (add 27 (c29 h) (add 33 (c59 h) (add 26 (c663 h st hn) (add 19 (c19 h) (add 20 (c57 h) (add 4 (c664 h st hn) (add 3 (c68 h st) (add 10 (c666 h st hn) (add 17 (c10 h) (add 25 (c11 h) (add 18 (c47 h) (add 11 (c180 h) (add 0 (c670 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c672 : Cut (flags t) 2199023255552 1040 := propagate (add 3 (c68 h st) (add 34 (c671 h st hn) (add 6 (c653 h st) (add 5 (c56 h) (add 12 (c609 h) (add 13 (c608 h) (add 26 (c610 h) (add 27 (c621 h) (add 17 (c10 h) (add 25 (c11 h) (add 18 (c47 h) (add 33 (c294 h) (add 20 (c117 h) (add 0 (c614 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h hn in
private theorem c673 : Cut (flags t) 2207748460096 17281462332 := propagate (add 1 (c633 hn) (add 0 (c414 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c674 : Cut (flags t) 2199024304128 262160 := propagate (add 3 (c68 h st) (add 10 (c672 h st hn) (add 25 (c650 h st) (add 34 (c671 h st hn) (add 33 (c16 h) (add 26 (c25 h) (add 11 (c651 h st) (add 17 (c70 h st) (add 27 (c12 h) (add 6 (c653 h st) (add 5 (c56 h) (add 12 (c609 h) (add 13 (c608 h) (add 19 (c57 h) (add 2 (c415 h) (add 9 (c1 h) (add 0 (c673 h hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c675 : Cut (flags t) 2199023255552 262164 := propagate (add 10 (c672 h st hn) (add 25 (c650 h st) (add 34 (c671 h st hn) (add 33 (c16 h) (add 20 (c674 h st hn) (add 19 (c623 h) (add 3 (c68 h st) (add 26 (c25 h) (add 11 (c651 h st) (add 17 (c70 h st) (add 27 (c12 h) (add 6 (c653 h st) (add 5 (c56 h) (add 9 (c2 h) (add 1 (c631 h) (add 0 (c125 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c676 : Cut (flags t) 2199023255552 262160 := propagate (add 10 (c672 h st hn) (add 11 (c651 h st) (add 25 (c650 h st) (add 3 (c68 h st) (add 34 (c671 h st hn) (add 6 (c653 h st) (add 33 (c16 h) (add 17 (c70 h st) (add 26 (c25 h) (add 27 (c12 h) (add 20 (c674 h st hn) (add 19 (c623 h) (add 2 (c675 h st hn) (add 9 (c76 h st) (add 0 (c632 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include hn in
private theorem c677 : Cut (flags t) 2199158262848 25871659580 := propagate (add 1 (c619 hn) (add 0 (c620 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c678 : Cut (flags t) 2199157473280 1179664 := propagate (add 13 (c608 h) (add 18 (c676 h st hn) (add 10 (c672 h st hn) (add 11 (c651 h st) (add 34 (c671 h st hn) (add 9 (c231 h) (add 2 (c76 h st) (add 19 (c3 h) (add 25 (c650 h st) (add 3 (c68 h st) (add 6 (c653 h st) (add 5 (c56 h) (add 12 (c609 h) (add 26 (c58 h) (add 33 (c412 h) (add 0 (c677 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include hn in
private theorem c679 : Cut (flags t) 2199091153984 25938768444 := propagate (add 1 (c612 hn) (add 0 (c613 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c680 : Cut (flags t) 2199023255552 1179664 := propagate (add 18 (c676 h st hn) (add 10 (c672 h st hn) (add 11 (c651 h st) (add 25 (c650 h st) (add 3 (c68 h st) (add 34 (c671 h st hn) (add 6 (c653 h st) (add 5 (c56 h) (add 12 (c609 h) (add 13 (c608 h) (add 9 (c231 h) (add 2 (c76 h st) (add 19 (c3 h) (add 27 (c678 h st hn) (add 26 (c12 h) (add 33 (c25 h) (add 0 (c679 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include hn in
private theorem c681 : Cut (flags t) 2199091678272 25938244156 := propagate (add 1 (c617 hn) (add 0 (c616 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c682 : Cut (flags t) 2199023255552 134348816 := propagate (add 20 (c680 h st hn) (add 19 (c57 h) (add 18 (c676 h st hn) (add 10 (c672 h st hn) (add 11 (c651 h st) (add 25 (c650 h st) (add 3 (c68 h st) (add 34 (c671 h st hn) (add 6 (c653 h st) (add 5 (c56 h) (add 12 (c609 h) (add 13 (c608 h) (add 26 (c12 h) (add 33 (c25 h) (add 9 (c124 h) (add 2 (c76 h st) (add 0 (c681 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include hn in
private theorem c683 : Cut (flags t) 2207748721728 17281200700 := propagate (add 1 (c636 hn) (add 0 (c635 hn) (nil (flags t)))) (by decide +kernel)
include h hn in
private theorem c684 : Cut (flags t) 2207748721728 17281200188 := propagate (add 9 (c683 hn) (add 1 (c414 h) (add 0 (c122 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c685 : Cut (flags t) 2207748721728 17281200184 := propagate (add 2 (c684 h hn) (add 9 (c76 h st) (add 0 (c637 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c686 : Cut (flags t) 2199023255552 131088 := propagate (add 18 (c676 h st hn) (add 10 (c672 h st hn) (add 11 (c651 h st) (add 25 (c650 h st) (add 3 (c68 h st) (add 34 (c671 h st hn) (add 6 (c653 h st) (add 5 (c56 h) (add 12 (c609 h) (add 13 (c608 h) (add 20 (c680 h st hn) (add 19 (c57 h) (add 27 (c682 h st hn) (add 26 (c58 h) (add 33 (c19 h) (add 0 (c685 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include hn in
private theorem c687 : Cut (flags t) 2207614635072 17415287356 := propagate (add 1 (c627 hn) (add 0 (c626 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c688 : Cut (flags t) 2207614238720 16 := propagate (add 17 (c686 h st hn) (add 18 (c676 h st hn) (add 27 (c428 h) (add 19 (c57 h) (add 10 (c672 h st hn) (add 11 (c651 h st) (add 9 (c35 h) (add 2 (c6 h) (add 25 (c650 h st) (add 3 (c68 h st) (add 34 (c671 h st hn) (add 6 (c653 h st) (add 5 (c56 h) (add 12 (c609 h) (add 13 (c608 h) (add 26 (c25 h) (add 0 (c687 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c689 : Cut (flags t) 2199024304128 16 := propagate (add 17 (c686 h st hn) (add 18 (c676 h st hn) (add 10 (c672 h st hn) (add 11 (c651 h st) (add 3 (c68 h st) (add 6 (c653 h st) (add 5 (c56 h) (add 12 (c609 h) (add 19 (c57 h) (add 33 (c688 h st hn) (add 26 (c19 h) (add 0 (c72 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include hn in
private theorem c690 : Cut (flags t) 2207747804224 17282118204 := propagate (add 1 (c630 hn) (add 0 (c629 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c691 : Cut (flags t) 2199023255552 16 := propagate (add 34 (c671 h st hn) (add 6 (c653 h st) (add 5 (c56 h) (add 12 (c609 h) (add 13 (c608 h) (add 3 (c68 h st) (add 10 (c672 h st hn) (add 25 (c650 h st) (add 11 (c651 h st) (add 18 (c676 h st hn) (add 17 (c686 h st hn) (add 2 (c6 h) (add 9 (c35 h) (add 20 (c689 h st hn) (add 27 (c108 h) (add 26 (c58 h) (add 33 (c75 h st) (add 19 (c291 h) (add 0 (c690 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c692 : Cut (flags t) 2199023649792 0 := propagate (add 4 (c691 h st hn) (add 3 (c102 h) (add 12 (c609 h) (add 13 (c608 h) (add 2 (c78 h st) (add 9 (c77 h st) (add 34 (c671 h st hn) (add 6 (c653 h st) (add 5 (c56 h) (add 11 (c35 h) (add 1 (c105 h) (add 33 (c628 h) (add 19 (c160 h) (add 20 (c57 h) (add 27 (c622 h) (add 0 (c108 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c693 : Cut (flags t) 2199023518720 135266304 := propagate (add 12 (c609 h) (add 13 (c608 h) (add 4 (c691 h st hn) (add 9 (c77 h st) (add 6 (c653 h st) (add 5 (c56 h) (add 2 (c78 h st) (add 34 (c671 h st hn) (add 11 (c231 h) (add 33 (c628 h) (add 19 (c160 h) (add 1 (c125 h) (add 17 (c692 h st hn) (add 25 (c116 h) (add 3 (c102 h) (add 26 (c12 h) (add 0 (c611 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c694 : Cut (flags t) 2199023518720 1048576 := propagate (add 17 (c692 h st hn) (add 4 (c691 h st hn) (add 25 (c116 h) (add 3 (c102 h) (add 12 (c609 h) (add 13 (c608 h) (add 2 (c78 h st) (add 9 (c77 h st) (add 34 (c671 h st hn) (add 6 (c653 h st) (add 5 (c56 h) (add 11 (c231 h) (add 33 (c628 h) (add 19 (c160 h) (add 1 (c125 h) (add 27 (c693 h st hn) (add 26 (c58 h) (add 0 (c618 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c695 : Cut (flags t) 2199023518720 0 := propagate (add 4 (c691 h st hn) (add 25 (c116 h) (add 3 (c102 h) (add 12 (c609 h) (add 13 (c608 h) (add 9 (c77 h st) (add 6 (c653 h st) (add 5 (c56 h) (add 17 (c692 h st hn) (add 20 (c694 h st hn) (add 19 (c57 h) (add 33 (c160 h) (add 26 (c25 h) (add 11 (c628 h) (add 27 (c638 h) (add 0 (c12 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c696 : Cut (flags t) 2199024305152 131072 := propagate (add 18 (c695 h st hn) (add 4 (c691 h st hn) (add 25 (c116 h) (add 3 (c102 h) (add 12 (c609 h) (add 13 (c608 h) (add 2 (c78 h st) (add 9 (c77 h st) (add 34 (c671 h st hn) (add 6 (c653 h st) (add 5 (c56 h) (add 11 (c281 h) (add 33 (c614 h) (add 19 (c57 h) (add 26 (c25 h) (add 27 (c12 h) (add 1 (c414 h) (add 0 (c634 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c697 : Cut (flags t) 2207613191168 131072 := propagate (add 12 (c609 h) (add 13 (c608 h) (add 4 (c691 h st hn) (add 9 (c77 h st) (add 6 (c653 h st) (add 5 (c56 h) (add 2 (c78 h st) (add 18 (c695 h st hn) (add 20 (c696 h st hn) (add 19 (c5 h) (add 1 (c125 h) (add 25 (c116 h) (add 3 (c102 h) (add 26 (c25 h) (add 11 (c628 h) (add 27 (c631 h) (add 0 (c12 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c698 : Cut (flags t) 2199023256576 131072 := propagate (add 18 (c695 h st hn) (add 4 (c691 h st hn) (add 25 (c116 h) (add 12 (c609 h) (add 13 (c608 h) (add 2 (c78 h st) (add 9 (c77 h st) (add 34 (c671 h st hn) (add 6 (c653 h st) (add 5 (c56 h) (add 20 (c696 h st hn) (add 19 (c5 h) (add 1 (c125 h) (add 33 (c697 h st hn) (add 11 (c17 h) (add 0 (c236 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c699 : Cut (flags t) 2199023256576 0 := propagate (add 4 (c691 h st hn) (add 25 (c116 h) (add 3 (c102 h) (add 12 (c609 h) (add 13 (c608 h) (add 2 (c78 h st) (add 9 (c77 h st) (add 6 (c653 h st) (add 5 (c56 h) (add 18 (c695 h st hn) (add 17 (c698 h st hn) (add 11 (c357 h) (add 1 (c105 h) (add 33 (c236 h) (add 19 (c624 h) (add 20 (c625 h) (add 0 (c623 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c700 : Cut (flags t) 2199023255552 0 := propagate (add 13 (c608 h) (add 12 (c609 h) (add 4 (c691 h st hn) (add 3 (c102 h) (add 25 (c116 h) (add 10 (c699 h st hn) (add 26 (c610 h) (add 27 (c621 h) (add 0 (c11 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c701 : Cut (flags t) 67108864 17180931072 := propagate (add 41 (c700 h st hn) (add 27 (c223 h) (add 0 (c28 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c702 : Cut (flags t) 8589936658 1840128 := propagate (add 41 (c700 h st hn) (add 5 (c32 h) (add 26 (c20 h) (add 3 (c102 h) (add 34 (c587 h) (add 13 (c701 h st hn) (add 6 (c104 h) (add 27 (c27 h) (add 0 (c237 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c703 : Cut (flags t) 8590068242 34346048 := propagate (add 41 (c700 h st hn) (add 5 (c32 h) (add 26 (c20 h) (add 20 (c702 h st hn) (add 27 (c260 h) (add 13 (c147 h) (add 3 (c102 h) (add 2 (c349 h) (add 34 (c26 h) (add 0 (c579 hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c704 : Cut (flags t) 8590068242 34345984 := propagate (add 41 (c700 h st hn) (add 5 (c32 h) (add 26 (c20 h) (add 3 (c102 h) (add 2 (c349 h) (add 20 (c702 h st hn) (add 13 (c147 h) (add 27 (c260 h) (add 6 (c703 h st hn) (add 34 (c33 h) (add 0 (c313 hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c705 : Cut (flags t) 8658487824 0 := propagate (add 41 (c700 h st hn) (add 13 (c147 h) (add 34 (c42 h) (add 27 (c428 h) (add 6 (c338 h) (add 0 (c26 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c706 : Cut (flags t) 395264 35132520 := propagate (add 41 (c700 h st hn) (add 26 (c20 h) (add 27 (c237 h) (add 34 (c108 h) (add 13 (c67 h st) (add 0 (c486 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c707 : Cut (flags t) 264210 1578016 := propagate (add 41 (c700 h st hn) (add 3 (c102 h) (add 25 (c116 h) (add 17 (c244 h) (add 26 (c20 h) (add 6 (c706 h st hn) (add 34 (c33 h) (add 13 (c104 h) (add 0 (c701 h st hn) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c708 : Cut (flags t) 8658495506 17348171308 := propagate (add 41 (c700 h st hn) (add 6 (c343 hn) (add 0 (c104 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c709 : Cut (flags t) 8590198802 529408 := propagate (add 41 (c700 h st hn) (add 5 (c32 h) (add 26 (c20 h) (add 25 (c116 h) (add 3 (c102 h) (add 17 (c244 h) (add 2 (c502 h) (add 20 (c707 h st hn) (add 34 (c520 h) (add 27 (c428 h) (add 9 (c705 h st hn) (add 13 (c77 h st) (add 0 (c708 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c710 : Cut (flags t) 8589936658 529408 := propagate (add 41 (c700 h st hn) (add 3 (c102 h) (add 25 (c116 h) (add 5 (c32 h) (add 26 (c20 h) (add 18 (c709 h st hn) (add 17 (c297 h) (add 9 (c704 h st hn) (add 2 (c76 h st) (add 0 (c152 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c711 : Cut (flags t) 8589934592 528432 := propagate (add 41 (c700 h st hn) (add 3 (c68 h st) (add 26 (c20 h) (add 0 (c298 h) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c712 : Cut (flags t) 67239970 792072 := propagate (add 6 (c60 h st) (add 2 (c76 h st) (add 20 (c4 h) (add 13 (c81 h st) (add 27 (c260 h) (add 0 (c170 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c713 : Cut (flags t) 8658094082 791552 := propagate (add 41 (c700 h st hn) (add 4 (c710 h st hn) (add 3 (c68 h st) (add 5 (c711 h st hn) (add 17 (c297 h) (add 9 (c712 h st) (add 2 (c349 h) (add 25 (c48 h) (add 6 (c60 h st) (add 34 (c582 h) (add 27 (c260 h) (add 13 (c37 h) (add 0 (c315 hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c714 : Cut (flags t) 8657045506 791552 := propagate (add 4 (c710 h st hn) (add 5 (c711 h st hn) (add 6 (c60 h st) (add 3 (c68 h st) (add 17 (c297 h) (add 9 (c712 h st) (add 20 (c713 h st hn) (add 34 (c587 h) (add 13 (c701 h st hn) (add 27 (c456 h) (add 0 (c170 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c715 : Cut (flags t) 8724294242 17248818204 := propagate (add 41 (c700 h st hn) (add 25 (c359 hn) (add 0 (c441 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c716 : Cut (flags t) 8590074402 68949000 := propagate (add 34 (c587 h) (add 2 (c349 h) (add 4 (c353 h) (add 11 (c71 h st) (add 6 (c60 h st) (add 27 (c170 h) (add 0 (c715 h st hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c717 : Cut (flags t) 8724286050 17248826396 := propagate (add 41 (c700 h st hn) (add 25 (c355 hn) (add 0 (c439 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c718 : Cut (flags t) 8590066210 68949000 := propagate (add 41 (c700 h st hn) (add 2 (c349 h) (add 4 (c353 h) (add 11 (c71 h st) (add 6 (c60 h st) (add 34 (c587 h) (add 13 (c716 h st hn) (add 27 (c28 h) (add 0 (c717 h st hn) (nil (flags t))))))))))) (by decide +kernel)
include h in
private theorem c719 : Cut (flags t) 135397376 262144 := propagate (add 25 (c448 h) (add 34 (c605 h) (add 0 (c417 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c720 : Cut (flags t) 8590066210 67900424 := propagate (add 41 (c700 h st hn) (add 6 (c60 h st) (add 2 (c349 h) (add 4 (c353 h) (add 11 (c71 h st) (add 20 (c718 h st hn) (add 13 (c37 h) (add 27 (c719 h) (add 25 (c11 h) (add 34 (c18 h) (add 0 (c293 hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c721 : Cut (flags t) 8590065698 67900424 := propagate (add 6 (c60 h st) (add 9 (c720 h st hn) (add 2 (c76 h st) (add 20 (c4 h) (add 13 (c81 h st) (add 27 (c719 h) (add 0 (c170 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c722 : Cut (flags t) 8589934626 67900424 := propagate (add 17 (c721 h st hn) (add 25 (c8 h) (add 0 (c447 h) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c723 : Cut (flags t) 8757968928 660992 := propagate (add 11 (c180 h) (add 6 (c60 h st) (add 2 (c76 h st) (add 20 (c3 h) (add 13 (c81 h st) (add 0 (c450 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c724 : Cut (flags t) 8589934626 67769352 := propagate (add 18 (c722 h st hn) (add 6 (c60 h st) (add 25 (c8 h) (add 27 (c10 h) (add 34 (c18 h) (add 11 (c180 h) (add 9 (c723 h st) (add 20 (c449 h) (add 13 (c443 h) (add 0 (c231 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c725 : Cut (flags t) 8724548130 8192 := propagate (add 20 (c428 h) (add 6 (c60 h st) (add 34 (c590 h) (add 0 (c231 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c726 : Cut (flags t) 8589935138 67646472 := propagate (add 41 (c700 h st hn) (add 18 (c722 h st hn) (add 17 (c724 h st hn) (add 25 (c47 h) (add 27 (c11 h) (add 6 (c60 h st) (add 4 (c366 h) (add 20 (c428 h) (add 2 (c6 h) (add 11 (c725 h st) (add 34 (c547 h) (add 0 (c365 hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c727 : Cut (flags t) 8589935138 67638280 := propagate (add 18 (c722 h st hn) (add 17 (c724 h st hn) (add 25 (c47 h) (add 27 (c11 h) (add 6 (c60 h st) (add 4 (c366 h) (add 13 (c726 h st hn) (add 11 (c376 h) (add 34 (c592 h) (add 0 (c374 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c728 : Cut (flags t) 8589934626 67638280 := propagate (add 6 (c60 h st) (add 18 (c722 h st hn) (add 17 (c724 h st hn) (add 2 (c6 h) (add 25 (c47 h) (add 27 (c11 h) (add 20 (c428 h) (add 9 (c727 h st hn) (add 13 (c81 h st) (add 0 (c235 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c729 : Cut (flags t) 8 0 := propagate (add 4 (c68 h st) (add 0 (c102 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c730 : Cut (flags t) 8791654432 5120 := propagate (add 11 (c336 h) (add 6 (c60 h st) (add 13 (c223 h) (add 0 (c460 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c731 : Cut (flags t) 8590065698 529408 := propagate (add 3 (c729 h st) (add 26 (c728 h st hn) (add 11 (c336 h) (add 18 (c714 h st hn) (add 6 (c60 h st) (add 27 (c730 h st) (add 13 (c170 h) (add 20 (c66 h st) (add 9 (c81 h st) (add 0 (c339 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c732 : Cut (flags t) 8589934626 529408 := propagate (add 3 (c729 h st) (add 6 (c60 h st) (add 26 (c728 h st hn) (add 25 (c48 h) (add 11 (c336 h) (add 18 (c714 h st hn) (add 17 (c731 h st hn) (add 27 (c9 h) (add 13 (c223 h) (add 20 (c227 h) (add 0 (c473 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c733 : Cut (flags t) 8589934594 529408 := propagate (add 41 (c700 h st hn) (add 5 (c732 h st hn) (add 26 (c20 h) (add 4 (c711 h st hn) (add 11 (c336 h) (add 0 (c710 h st hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c734 : Cut (flags t) 8590196736 660512 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 26 (c20 h) (add 11 (c336 h) (add 25 (c48 h) (add 4 (c711 h st hn) (add 27 (c9 h) (add 13 (c223 h) (add 6 (c237 h) (add 20 (c227 h) (add 0 (c472 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c735 : Cut (flags t) 8724414464 529440 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 17 (c734 h st hn) (add 4 (c711 h st hn) (add 2 (c502 h) (add 26 (c20 h) (add 11 (c336 h) (add 13 (c223 h) (add 6 (c237 h) (add 9 (c461 h) (add 0 (c91 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c736 : Cut (flags t) 8590204928 529440 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 27 (c735 h st hn) (add 17 (c734 h st hn) (add 4 (c711 h st hn) (add 2 (c502 h) (add 26 (c20 h) (add 11 (c336 h) (add 25 (c48 h) (add 1 (c733 h st hn) (add 34 (c486 h) (add 20 (c108 h) (add 9 (c705 h st hn) (add 6 (c318 h) (add 0 (c91 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c737 : Cut (flags t) 8590196736 529440 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 26 (c20 h) (add 11 (c336 h) (add 25 (c48 h) (add 4 (c711 h st hn) (add 17 (c734 h st hn) (add 27 (c735 h st hn) (add 13 (c736 h st hn) (add 9 (c77 h st) (add 20 (c705 h st hn) (add 6 (c706 h st hn) (add 34 (c108 h) (add 0 (c572 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c738 : Cut (flags t) 8589934592 136060928 := propagate (add 41 (c700 h st hn) (add 34 (c587 h) (add 0 (c28 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c739 : Cut (flags t) 8658225744 168571942 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 34 (c312 hn) (add 0 (c580 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c740 : Cut (flags t) 8658225680 168571942 := propagate (add 6 (c739 h st hn) (add 0 (c578 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c741 : Cut (flags t) 8589934592 134755360 := propagate (add 41 (c700 h st hn) (add 26 (c20 h) (add 18 (c737 h st hn) (add 17 (c297 h) (add 11 (c336 h) (add 25 (c48 h) (add 4 (c711 h st hn) (add 1 (c733 h st hn) (add 9 (c77 h st) (add 2 (c78 h st) (add 20 (c738 h st hn) (add 0 (c740 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c742 : Cut (flags t) 1189904 529442 := propagate (add 3 (c729 h st) (add 9 (c147 h) (add 2 (c76 h st) (add 6 (c91 h st) (add 0 (c318 h) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c743 : Cut (flags t) 0 1835520 := propagate (add 2 (c76 h st) (add 0 (c4 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c744 : Cut (flags t) 8589934592 134747168 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 26 (c20 h) (add 18 (c737 h st hn) (add 17 (c297 h) (add 11 (c336 h) (add 25 (c48 h) (add 4 (c711 h st hn) (add 1 (c733 h st hn) (add 13 (c741 h st hn) (add 34 (c486 h) (add 20 (c742 h st) (add 6 (c27 h) (add 9 (c743 h st) (add 2 (c90 h st) (add 0 (c299 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c745 : Cut (flags t) 8589934592 529440 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 1 (c733 h st hn) (add 26 (c20 h) (add 4 (c711 h st hn) (add 25 (c48 h) (add 11 (c336 h) (add 18 (c737 h st hn) (add 17 (c297 h) (add 27 (c744 h st hn) (add 13 (c223 h) (add 6 (c237 h) (add 20 (c260 h) (add 34 (c565 h) (add 9 (c743 h st) (add 2 (c90 h st) (add 0 (c454 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c746 : Cut (flags t) 8589934608 791552 := propagate (add 5 (c745 h st hn) (add 2 (c353 h) (add 0 (c80 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c747 : Cut (flags t) 8724291588 1840128 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 9 (c743 h st) (add 34 (c587 h) (add 11 (c275 h) (add 4 (c746 h st hn) (add 5 (c745 h st hn) (add 6 (c60 h st) (add 1 (c733 h st hn) (add 25 (c442 h) (add 26 (c457 h) (add 0 (c360 hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c748 : Cut (flags t) 8590076516 17349481490 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 26 (c301 hn) (add 0 (c11 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c749 : Cut (flags t) 8590073860 1840128 := propagate (add 9 (c743 h st) (add 34 (c587 h) (add 11 (c275 h) (add 4 (c746 h st hn) (add 5 (c745 h st hn) (add 6 (c60 h st) (add 1 (c733 h st hn) (add 27 (c747 h st hn) (add 25 (c117 h) (add 0 (c748 h st hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c750 : Cut (flags t) 8589934592 918528 := propagate (add 3 (c729 h st) (add 26 (c297 h) (add 25 (c447 h) (add 0 (c8 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c751 : Cut (flags t) 8589942784 102503424 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 17 (c750 h st) (add 2 (c749 h st hn) (add 9 (c743 h st) (add 34 (c587 h) (add 11 (c275 h) (add 4 (c746 h st hn) (add 5 (c745 h st hn) (add 6 (c60 h st) (add 1 (c733 h st hn) (add 27 (c11 h) (add 0 (c358 hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c752 : Cut (flags t) 8657185376 17215263766 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 27 (c300 hn) (add 0 (c455 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c753 : Cut (flags t) 8589942784 35394560 := propagate (add 17 (c750 h st) (add 2 (c749 h st hn) (add 9 (c743 h st) (add 34 (c587 h) (add 11 (c275 h) (add 4 (c746 h st hn) (add 5 (c745 h st hn) (add 6 (c60 h st) (add 1 (c733 h st hn) (add 26 (c751 h st hn) (add 0 (c752 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c754 : Cut (flags t) 8589942784 1840128 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 17 (c750 h st) (add 4 (c746 h st hn) (add 5 (c745 h st hn) (add 6 (c60 h st) (add 1 (c733 h st hn) (add 34 (c587 h) (add 9 (c743 h st) (add 11 (c275 h) (add 2 (c749 h st hn) (add 25 (c753 h st hn) (add 26 (c48 h) (add 27 (c117 h) (add 0 (c440 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c755 : Cut (flags t) 8623497216 791552 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 20 (c754 h st hn) (add 9 (c147 h) (add 2 (c76 h st) (add 17 (c750 h st) (add 4 (c746 h st hn) (add 11 (c71 h st) (add 34 (c565 h) (add 27 (c719 h) (add 5 (c745 h st hn) (add 6 (c60 h st) (add 1 (c733 h st hn) (add 26 (c48 h) (add 0 (c295 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c756 : Cut (flags t) 8589942784 791552 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 17 (c750 h st) (add 4 (c746 h st hn) (add 11 (c71 h st) (add 5 (c745 h st hn) (add 6 (c60 h st) (add 1 (c733 h st hn) (add 20 (c754 h st hn) (add 9 (c147 h) (add 27 (c719 h) (add 34 (c565 h) (add 2 (c76 h st) (add 25 (c755 h st hn) (add 26 (c11 h) (add 0 (c319 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c757 : Cut (flags t) 8658225760 168571926 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 34 (c314 hn) (add 0 (c581 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c758 : Cut (flags t) 8590983168 34345984 := propagate (add 3 (c729 h st) (add 17 (c750 h st) (add 27 (c719 h) (add 5 (c745 h st hn) (add 13 (c756 h st hn) (add 2 (c82 h st) (add 9 (c81 h st) (add 4 (c746 h st hn) (add 11 (c71 h st) (add 6 (c60 h st) (add 1 (c733 h st hn) (add 26 (c11 h) (add 0 (c757 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c759 : Cut (flags t) 8590983168 791552 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 5 (c745 h st hn) (add 13 (c756 h st hn) (add 2 (c82 h st) (add 9 (c81 h st) (add 17 (c750 h st) (add 4 (c746 h st hn) (add 11 (c71 h st) (add 6 (c60 h st) (add 1 (c733 h st hn) (add 27 (c719 h) (add 25 (c758 h st hn) (add 34 (c18 h) (add 26 (c48 h) (add 0 (c292 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c760 : Cut (flags t) 8724286048 17248826390 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 25 (c438 hn) (add 0 (c354 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c761 : Cut (flags t) 8589934592 791552 := propagate (add 3 (c729 h st) (add 5 (c745 h st hn) (add 6 (c60 h st) (add 1 (c733 h st hn) (add 4 (c746 h st hn) (add 17 (c750 h st) (add 11 (c71 h st) (add 13 (c756 h st hn) (add 9 (c81 h st) (add 2 (c82 h st) (add 20 (c759 h st hn) (add 34 (c587 h) (add 27 (c738 h st hn) (add 26 (c701 h st hn) (add 0 (c760 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c762 : Cut (flags t) 8724546144 102251542 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 34 (c364 hn) (add 0 (c547 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c763 : Cut (flags t) 8590065664 68695060 := propagate (add 3 (c729 h st) (add 18 (c761 h st hn) (add 25 (c47 h) (add 27 (c11 h) (add 5 (c745 h st hn) (add 9 (c81 h st) (add 6 (c60 h st) (add 1 (c733 h st hn) (add 11 (c122 h) (add 0 (c762 h st hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c764 : Cut (flags t) 8590197296 1060866 := propagate (add 6 (c60 h st) (add 11 (c361 h) (add 34 (c34 h) (add 0 (c231 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c765 : Cut (flags t) 8589934592 1586180 := propagate (add 3 (c729 h st) (add 5 (c745 h st hn) (add 9 (c81 h st) (add 18 (c761 h st hn) (add 1 (c733 h st hn) (add 4 (c764 h st) (add 11 (c122 h) (add 26 (c336 h) (add 25 (c180 h) (add 17 (c763 h st hn) (add 0 (c8 h) (nil (flags t))))))))))))) (by decide +kernel)
include h in
private theorem c766 : Cut (flags t) 33817088 1030 := propagate (add 4 (c116 h) (add 11 (c180 h) (add 0 (c122 h) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c767 : Cut (flags t) 0 33698816 := propagate (add 3 (c729 h st) (add 26 (c8 h) (add 27 (c9 h) (add 0 (c223 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c768 : Cut (flags t) 8589934592 537604 := propagate (add 3 (c729 h st) (add 18 (c761 h st hn) (add 5 (c745 h st hn) (add 1 (c733 h st hn) (add 9 (c81 h st) (add 20 (c765 h st hn) (add 25 (c766 h) (add 17 (c767 h st) (add 27 (c428 h) (add 26 (c11 h) (add 4 (c302 h) (add 11 (c336 h) (add 0 (c122 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c769 : Cut (flags t) 67510784 134222854 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 6 (c569 h) (add 20 (c147 h) (add 19 (c257 h) (add 25 (c47 h) (add 34 (c108 h) (add 11 (c486 h) (add 33 (c336 h) (add 4 (c74 h st) (add 5 (c21 h) (add 0 (c491 hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c770 : Cut (flags t) 201728624 8625069062 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 34 (c232 hn) (add 0 (c541 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c771 : Cut (flags t) 67510784 8589939718 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 27 (c769 h st hn) (add 6 (c569 h) (add 20 (c147 h) (add 19 (c257 h) (add 25 (c47 h) (add 11 (c124 h) (add 4 (c74 h st) (add 5 (c21 h) (add 0 (c770 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c772 : Cut (flags t) 67510784 5126 := propagate (add 19 (c257 h) (add 6 (c569 h) (add 27 (c769 h st hn) (add 33 (c771 h st hn) (add 11 (c336 h) (add 5 (c745 h st hn) (add 0 (c460 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c773 : Cut (flags t) 67510784 5124 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 19 (c257 h) (add 1 (c772 h st hn) (add 33 (c733 h st hn) (add 11 (c124 h) (add 4 (c74 h st) (add 5 (c21 h) (add 6 (c60 h st) (add 27 (c170 h) (add 0 (c233 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c774 : Cut (flags t) 67510274 5124 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 9 (c773 h st hn) (add 19 (c257 h) (add 33 (c733 h st hn) (add 5 (c21 h) (add 6 (c60 h st) (add 20 (c235 h) (add 27 (c170 h) (add 0 (c428 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c775 : Cut (flags t) 201728000 8589939716 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 20 (c260 h) (add 1 (c774 h st hn) (add 9 (c773 h st hn) (add 11 (c367 h) (add 19 (c257 h) (add 25 (c47 h) (add 5 (c21 h) (add 6 (c60 h st) (add 4 (c79 h st) (add 34 (c542 h) (add 0 (c234 hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c776 : Cut (flags t) 201728000 5124 := propagate (add 19 (c257 h) (add 33 (c775 h st hn) (add 5 (c745 h st hn) (add 0 (c730 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c777 : Cut (flags t) 8658495584 17348171270 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 4 (c344 hn) (add 0 (c302 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c778 : Cut (flags t) 8657444864 5124 := propagate (add 1 (c774 h st hn) (add 27 (c776 h st hn) (add 9 (c773 h st hn) (add 11 (c367 h) (add 25 (c47 h) (add 34 (c486 h) (add 20 (c108 h) (add 6 (c318 h) (add 19 (c257 h) (add 5 (c745 h st hn) (add 0 (c777 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c779 : Cut (flags t) 67510272 5124 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 25 (c47 h) (add 19 (c257 h) (add 9 (c773 h st hn) (add 11 (c367 h) (add 1 (c774 h st hn) (add 27 (c776 h st hn) (add 34 (c486 h) (add 20 (c108 h) (add 6 (c318 h) (add 33 (c778 h st hn) (add 5 (c21 h) (add 4 (c79 h st) (add 0 (c169 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c780 : Cut (flags t) 135145568 25871521300 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c201 hn) (add 0 (c202 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c781 : Cut (flags t) 401408 8589940228 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 26 (c779 h st hn) (add 5 (c22 h) (add 6 (c60 h st) (add 19 (c24 h) (add 25 (c47 h) (add 27 (c11 h) (add 20 (c428 h) (add 11 (c367 h) (add 4 (c79 h st) (add 34 (c533 h) (add 0 (c780 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c782 : Cut (flags t) 135146016 4 := propagate (add 6 (c60 h st) (add 4 (c204 h) (add 1 (c203 h) (add 0 (c122 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c783 : Cut (flags t) 135144048 25871522820 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c199 hn) (add 0 (c200 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c784 : Cut (flags t) 401408 8589939716 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 25 (c47 h) (add 26 (c779 h st hn) (add 27 (c11 h) (add 20 (c428 h) (add 5 (c22 h) (add 19 (c24 h) (add 6 (c60 h st) (add 9 (c781 h st hn) (add 34 (c532 h) (add 11 (c782 h st) (add 4 (c15 h) (add 0 (c783 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c785 : Cut (flags t) 8724554336 102243350 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 34 (c591 hn) (add 0 (c373 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c786 : Cut (flags t) 401920 7172 := propagate (add 3 (c729 h st) (add 33 (c784 h st hn) (add 19 (c291 h) (add 5 (c745 h st hn) (add 6 (c60 h st) (add 1 (c733 h st hn) (add 25 (c47 h) (add 26 (c779 h st hn) (add 27 (c11 h) (add 20 (c428 h) (add 4 (c361 h) (add 0 (c785 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c787 : Cut (flags t) 401920 5124 := propagate (add 3 (c729 h st) (add 33 (c784 h st hn) (add 19 (c291 h) (add 5 (c745 h st hn) (add 6 (c60 h st) (add 1 (c733 h st hn) (add 25 (c47 h) (add 26 (c779 h st hn) (add 27 (c11 h) (add 11 (c786 h st hn) (add 4 (c122 h) (add 0 (c377 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c788 : Cut (flags t) 401408 5124 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 25 (c47 h) (add 26 (c779 h st hn) (add 27 (c11 h) (add 20 (c428 h) (add 33 (c784 h st hn) (add 19 (c291 h) (add 1 (c733 h st hn) (add 5 (c745 h st hn) (add 6 (c60 h st) (add 9 (c787 h st hn) (add 11 (c367 h) (add 4 (c79 h st) (add 34 (c565 h) (add 0 (c375 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c789 : Cut (flags t) 8757979168 136704 := propagate (add 6 (c60 h st) (add 19 (c723 h st) (add 0 (c446 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c790 : Cut (flags t) 8724424736 5636 := propagate (add 3 (c729 h st) (add 6 (c60 h st) (add 17 (c788 h st hn) (add 25 (c789 h st) (add 26 (c8 h) (add 20 (c473 h) (add 19 (c311 h) (add 0 (c3 h) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c791 : Cut (flags t) 8589934592 138240 := propagate (add 3 (c729 h st) (add 25 (c180 h) (add 26 (c336 h) (add 0 (c8 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c792 : Cut (flags t) 8724423168 5124 := propagate (add 3 (c729 h st) (add 17 (c788 h st hn) (add 11 (c791 h st) (add 20 (c147 h) (add 19 (c41 h) (add 1 (c733 h st hn) (add 26 (c227 h) (add 25 (c766 h) (add 0 (c8 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c793 : Cut (flags t) 8724422656 5124 := propagate (add 3 (c729 h st) (add 17 (c788 h st hn) (add 11 (c791 h st) (add 9 (c792 h st hn) (add 5 (c790 h st hn) (add 19 (c745 h st hn) (add 26 (c311 h) (add 25 (c412 h) (add 4 (c116 h) (add 0 (c294 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c794 : Cut (flags t) 202123328 8624674358 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 34 (c249 hn) (add 0 (c555 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c795 : Cut (flags t) 134490112 1054260 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 33 (c793 h st hn) (add 26 (c22 h) (add 6 (c237 h) (add 25 (c13 h) (add 19 (c21 h) (add 17 (c788 h st hn) (add 1 (c135 h) (add 0 (c794 h st hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c796 : Cut (flags t) 134490112 5684 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 33 (c793 h st hn) (add 26 (c22 h) (add 6 (c237 h) (add 25 (c13 h) (add 19 (c21 h) (add 17 (c788 h st hn) (add 20 (c795 h st hn) (add 34 (c477 h) (add 1 (c273 h) (add 0 (c272 hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c797 : Cut (flags t) 202123344 25803494950 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 20 (c250 hn) (add 0 (c274 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c798 : Cut (flags t) 134490112 5668 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 33 (c793 h st hn) (add 26 (c22 h) (add 6 (c237 h) (add 25 (c13 h) (add 19 (c21 h) (add 17 (c788 h st hn) (add 4 (c796 h st hn) (add 34 (c516 h) (add 1 (c104 h) (add 0 (c797 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c799 : Cut (flags t) 134488064 5668 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 33 (c793 h st hn) (add 26 (c22 h) (add 6 (c237 h) (add 25 (c13 h) (add 19 (c21 h) (add 17 (c788 h st hn) (add 11 (c798 h st hn) (add 4 (c85 h st) (add 34 (c15 h) (add 20 (c562 h) (add 1 (c135 h) (add 0 (c549 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c800 : Cut (flags t) 134488064 5156 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 33 (c793 h st hn) (add 17 (c788 h st hn) (add 26 (c22 h) (add 19 (c21 h) (add 25 (c13 h) (add 6 (c237 h) (add 9 (c799 h st hn) (add 20 (c147 h) (add 1 (c125 h) (add 34 (c552 h) (add 11 (c253 h) (add 4 (c15 h) (add 0 (c246 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c801 : Cut (flags t) 134488576 7172 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 20 (c147 h) (add 5 (c800 h st hn) (add 6 (c60 h st) (add 33 (c793 h st hn) (add 17 (c788 h st hn) (add 25 (c180 h) (add 26 (c8 h) (add 19 (c227 h) (add 34 (c554 h) (add 4 (c15 h) (add 1 (c248 h) (add 0 (c247 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c802 : Cut (flags t) 202123808 4 := propagate (add 6 (c60 h st) (add 4 (c255 h) (add 1 (c253 h) (add 0 (c122 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c803 : Cut (flags t) 134488576 5124 := propagate (add 3 (c729 h st) (add 5 (c800 h st hn) (add 6 (c60 h st) (add 33 (c793 h st hn) (add 17 (c788 h st hn) (add 11 (c801 h st hn) (add 19 (c124 h) (add 26 (c802 h st) (add 25 (c8 h) (add 1 (c766 h) (add 0 (c219 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c804 : Cut (flags t) 168568930 25837049364 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 20 (c218 hn) (add 0 (c222 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c805 : Cut (flags t) 168568928 25837049366 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 20 (c217 hn) (add 0 (c221 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c806 : Cut (flags t) 168568928 25837049364 := propagate (add 1 (c804 h st hn) (add 0 (c805 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c807 : Cut (flags t) 134490112 67113988 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 5 (c800 h st hn) (add 9 (c803 h st hn) (add 4 (c79 h st) (add 6 (c60 h st) (add 33 (c793 h st hn) (add 17 (c788 h st hn) (add 25 (c8 h) (add 19 (c24 h) (add 34 (c533 h) (add 0 (c806 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c808 : Cut (flags t) 202123360 25804543508 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c252 hn) (add 0 (c251 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c809 : Cut (flags t) 135014400 5124 := propagate (add 26 (c807 h st hn) (add 25 (c13 h) (add 5 (c800 h st hn) (add 9 (c803 h st hn) (add 4 (c79 h st) (add 6 (c60 h st) (add 33 (c793 h st hn) (add 17 (c788 h st hn) (add 20 (c54 h) (add 34 (c556 h) (add 0 (c808 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c810 : Cut (flags t) 202647648 25804019220 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c267 hn) (add 0 (c268 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c811 : Cut (flags t) 134490112 5124 := propagate (add 5 (c800 h st hn) (add 9 (c803 h st hn) (add 4 (c79 h st) (add 6 (c60 h st) (add 33 (c793 h st hn) (add 17 (c788 h st hn) (add 26 (c807 h st hn) (add 25 (c13 h) (add 19 (c809 h st hn) (add 20 (c3 h) (add 34 (c53 h) (add 0 (c810 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c812 : Cut (flags t) 17381990496 8624676372 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c551 hn) (add 0 (c550 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c813 : Cut (flags t) 134488064 5124 := propagate (add 3 (c729 h st) (add 17 (c788 h st hn) (add 33 (c793 h st hn) (add 5 (c800 h st hn) (add 6 (c60 h st) (add 9 (c803 h st hn) (add 4 (c79 h st) (add 11 (c811 h st hn) (add 25 (c180 h) (add 34 (c15 h) (add 26 (c8 h) (add 20 (c562 h) (add 19 (c3 h) (add 0 (c812 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c814 : Cut (flags t) 17281329184 0 := propagate (add 6 (c523 h) (add 0 (c60 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c815 : Cut (flags t) 270336 5124 := propagate (add 3 (c729 h st) (add 17 (c788 h st hn) (add 27 (c813 h st hn) (add 25 (c9 h) (add 20 (c187 h) (add 26 (c10 h) (add 9 (c182 h) (add 4 (c116 h) (add 11 (c180 h) (add 34 (c183 h) (add 19 (c3 h) (add 5 (c181 h) (add 0 (c814 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c816 : Cut (flags t) 67633184 8192 := propagate (add 6 (c60 h st) (add 12 (c61 h st) (add 20 (c63 h st) (add 27 (c54 h) (add 0 (c65 h st) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c817 : Cut (flags t) 100927520 8192 := propagate (add 19 (c816 h st) (add 6 (c60 h st) (add 12 (c61 h st) (add 10 (c46 h) (add 33 (c48 h) (add 9 (c81 h st) (add 0 (c124 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c818 : Cut (flags t) 264224 533504 := propagate (add 6 (c60 h st) (add 12 (c61 h st) (add 9 (c81 h st) (add 2 (c82 h st) (add 33 (c768 h st hn) (add 0 (c124 h) (nil (flags t)))))))) (by decide +kernel)
include h st in
private theorem c819 : Cut (flags t) 67108896 1187840 := propagate (add 19 (c816 h st) (add 6 (c60 h st) (add 12 (c61 h st) (add 27 (c227 h) (add 0 (c66 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c820 : Cut (flags t) 67373600 8192 := propagate (add 19 (c816 h st) (add 10 (c818 h st hn) (add 6 (c60 h st) (add 12 (c61 h st) (add 17 (c35 h) (add 33 (c124 h) (add 4 (c302 h) (add 20 (c819 h st) (add 2 (c329 h) (add 1 (c328 h) (add 0 (c122 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c821 : Cut (flags t) 8658357344 17348309524 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c325 hn) (add 0 (c324 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c822 : Cut (flags t) 8657307680 8192 := propagate (add 3 (c729 h st) (add 6 (c60 h st) (add 12 (c61 h st) (add 9 (c820 h st hn) (add 4 (c77 h st) (add 19 (c816 h st) (add 10 (c818 h st hn) (add 2 (c76 h st) (add 17 (c89 h st) (add 20 (c819 h st) (add 25 (c817 h st) (add 27 (c468 h) (add 34 (c652 h) (add 0 (c821 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c823 : Cut (flags t) 68422752 25938244116 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c159 hn) (add 0 (c158 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c824 : Cut (flags t) 67373088 8192 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 6 (c60 h st) (add 12 (c61 h st) (add 19 (c816 h st) (add 25 (c817 h st) (add 10 (c818 h st hn) (add 9 (c820 h st hn) (add 2 (c76 h st) (add 4 (c77 h st) (add 17 (c89 h st) (add 20 (c819 h st) (add 33 (c822 h st hn) (add 27 (c93 h st) (add 34 (c652 h) (add 0 (c823 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c825 : Cut (flags t) 8725466208 17281200660 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c419 hn) (add 0 (c418 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c826 : Cut (flags t) 264224 67641856 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 10 (c818 h st hn) (add 25 (c650 h st) (add 6 (c60 h st) (add 12 (c61 h st) (add 33 (c24 h) (add 2 (c76 h st) (add 4 (c77 h st) (add 17 (c89 h st) (add 20 (c3 h) (add 27 (c12 h) (add 34 (c560 h) (add 0 (c825 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c827 : Cut (flags t) 8725466656 16 := propagate (add 6 (c60 h st) (add 1 (c414 h) (add 2 (c420 h) (add 0 (c122 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c828 : Cut (flags t) 264224 67641344 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 6 (c60 h st) (add 12 (c61 h st) (add 33 (c24 h) (add 10 (c818 h st hn) (add 25 (c650 h st) (add 9 (c826 h st hn) (add 17 (c35 h) (add 4 (c362 h) (add 27 (c12 h) (add 20 (c827 h st) (add 2 (c92 h st) (add 34 (c231 h) (add 1 (c122 h) (add 0 (c588 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c829 : Cut (flags t) 8590197792 67115008 := propagate (add 3 (c729 h st) (add 6 (c60 h st) (add 25 (c650 h st) (add 4 (c651 h st) (add 1 (c361 h) (add 9 (c83 h st) (add 27 (c277 h) (add 17 (c362 h) (add 0 (c366 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c830 : Cut (flags t) 8589934624 533504 := propagate (add 6 (c60 h st) (add 12 (c61 h st) (add 2 (c82 h st) (add 0 (c768 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c831 : Cut (flags t) 262176 67641344 := propagate (add 41 (c700 h st hn) (add 6 (c60 h st) (add 12 (c61 h st) (add 33 (c24 h) (add 10 (c830 h st hn) (add 11 (c828 h st hn) (add 0 (c829 h st) (nil (flags t))))))))) (by decide +kernel)
include h st in
private theorem c832 : Cut (flags t) 8589935648 792576 := propagate (add 6 (c60 h st) (add 4 (c651 h st) (add 2 (c84 h st) (add 0 (c353 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c833 : Cut (flags t) 32 67641348 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 6 (c60 h st) (add 12 (c61 h st) (add 33 (c24 h) (add 10 (c830 h st hn) (add 18 (c831 h st hn) (add 11 (c832 h st) (add 25 (c650 h st) (add 4 (c353 h) (add 17 (c70 h st) (add 20 (c5 h) (add 27 (c12 h) (add 9 (c1 h) (add 1 (c414 h) (add 34 (c603 h) (add 0 (c413 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c834 : Cut (flags t) 135269444 262160 := propagate (add 9 (c76 h st) (add 34 (c603 h) (add 0 (c415 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c835 : Cut (flags t) 32 67641344 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 6 (c60 h st) (add 12 (c61 h st) (add 33 (c24 h) (add 10 (c830 h st hn) (add 25 (c650 h st) (add 18 (c831 h st hn) (add 11 (c832 h st) (add 2 (c833 h st hn) (add 9 (c76 h st) (add 1 (c349 h) (add 4 (c78 h st) (add 17 (c70 h st) (add 27 (c12 h) (add 20 (c834 h st) (add 34 (c587 h) (add 0 (c348 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c836 : Cut (flags t) 8725728352 17280938516 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c432 hn) (add 0 (c431 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c837 : Cut (flags t) 8589934624 67379200 := propagate (add 3 (c729 h st) (add 6 (c60 h st) (add 12 (c61 h st) (add 19 (c835 h st hn) (add 20 (c63 h st) (add 9 (c7 h) (add 10 (c81 h st) (add 25 (c650 h st) (add 4 (c77 h st) (add 11 (c651 h st) (add 17 (c70 h st) (add 27 (c12 h) (add 2 (c31 h) (add 34 (c55 h) (add 0 (c836 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c838 : Cut (flags t) 32 67379200 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 6 (c60 h st) (add 12 (c61 h st) (add 19 (c835 h st hn) (add 20 (c63 h st) (add 9 (c7 h) (add 10 (c81 h st) (add 4 (c77 h st) (add 11 (c651 h st) (add 25 (c650 h st) (add 2 (c31 h) (add 17 (c70 h st) (add 27 (c12 h) (add 33 (c837 h st hn) (add 34 (c16 h) (add 1 (c535 h) (add 0 (c534 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c839 : Cut (flags t) 136055904 25870610964 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c205 hn) (add 0 (c206 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c840 : Cut (flags t) 32 8657182720 := propagate (add 3 (c729 h st) (add 19 (c835 h st hn) (add 6 (c60 h st) (add 12 (c61 h st) (add 20 (c63 h st) (add 18 (c838 h st hn) (add 34 (c477 h) (add 9 (c7 h) (add 10 (c81 h st) (add 4 (c77 h st) (add 11 (c651 h st) (add 25 (c650 h st) (add 2 (c31 h) (add 27 (c12 h) (add 0 (c839 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c841 : Cut (flags t) 1969248 26004697620 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c110 hn) (add 0 (c111 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c842 : Cut (flags t) 32 8657051648 := propagate (add 19 (c835 h st hn) (add 6 (c60 h st) (add 12 (c61 h st) (add 20 (c63 h st) (add 18 (c838 h st hn) (add 34 (c477 h) (add 9 (c7 h) (add 10 (c81 h st) (add 4 (c77 h st) (add 11 (c651 h st) (add 25 (c650 h st) (add 2 (c31 h) (add 17 (c840 h st hn) (add 27 (c428 h) (add 0 (c841 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c843 : Cut (flags t) 32 67117056 := propagate (add 6 (c60 h st) (add 12 (c61 h st) (add 19 (c835 h st hn) (add 20 (c63 h st) (add 9 (c7 h) (add 10 (c81 h st) (add 25 (c650 h st) (add 18 (c838 h st hn) (add 33 (c842 h st hn) (add 17 (c291 h) (add 0 (c412 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c844 : Cut (flags t) 68421232 25938245636 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c157 hn) (add 0 (c156 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c845 : Cut (flags t) 68421232 25804027908 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 27 (c844 h st hn) (add 1 (c262 h) (add 0 (c261 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c846 : Cut (flags t) 263200 139264 := propagate (add 26 (c843 h st hn) (add 11 (c824 h st hn) (add 4 (c651 h st) (add 33 (c302 h) (add 6 (c60 h st) (add 12 (c61 h st) (add 9 (c83 h st) (add 2 (c84 h st) (add 25 (c650 h st) (add 19 (c816 h st) (add 20 (c819 h st) (add 34 (c52 h) (add 0 (c845 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c847 : Cut (flags t) 263200 8192 := propagate (add 3 (c729 h st) (add 26 (c843 h st hn) (add 11 (c824 h st hn) (add 19 (c816 h st) (add 6 (c60 h st) (add 12 (c61 h st) (add 4 (c651 h st) (add 2 (c84 h st) (add 9 (c83 h st) (add 17 (c846 h st hn) (add 1 (c105 h) (add 27 (c228 h) (add 20 (c165 h) (add 0 (c66 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c848 : Cut (flags t) 262176 8192 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 26 (c843 h st hn) (add 19 (c816 h st) (add 6 (c60 h st) (add 12 (c61 h st) (add 11 (c824 h st hn) (add 10 (c847 h st hn) (add 9 (c81 h st) (add 2 (c82 h st) (add 27 (c223 h) (add 25 (c180 h) (add 33 (c830 h st hn) (add 20 (c66 h st) (add 34 (c652 h) (add 17 (c767 h st) (add 4 (c15 h) (add 1 (c165 h) (add 0 (c164 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c849 : Cut (flags t) 17248158320 8758508548 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c510 hn) (add 0 (c508 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c850 : Cut (flags t) 131104 11264 := propagate (add 6 (c60 h st) (add 12 (c61 h st) (add 26 (c843 h st hn) (add 19 (c816 h st) (add 27 (c223 h) (add 20 (c66 h st) (add 18 (c848 h st hn) (add 33 (c761 h st hn) (add 2 (c82 h st) (add 9 (c81 h st) (add 25 (c180 h) (add 4 (c14 h) (add 34 (c281 h) (add 0 (c849 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c851 : Cut (flags t) 17180000304 9216 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 25 (c116 h) (add 11 (c850 h st hn) (add 6 (c60 h st) (add 12 (c61 h st) (add 26 (c843 h st hn) (add 19 (c816 h st) (add 27 (c223 h) (add 20 (c66 h st) (add 18 (c848 h st hn) (add 33 (c761 h st hn) (add 2 (c82 h st) (add 9 (c81 h st) (add 1 (c33 h) (add 0 (c513 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c852 : Cut (flags t) 68291184 25938375684 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c148 hn) (add 0 (c149 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c853 : Cut (flags t) 131120 9216 := propagate (add 11 (c850 h st hn) (add 6 (c60 h st) (add 12 (c61 h st) (add 26 (c843 h st hn) (add 19 (c816 h st) (add 27 (c223 h) (add 20 (c66 h st) (add 18 (c848 h st hn) (add 33 (c761 h st hn) (add 2 (c82 h st) (add 9 (c81 h st) (add 25 (c116 h) (add 34 (c851 h st hn) (add 0 (c852 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c854 : Cut (flags t) 17248160352 8758506516 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c512 hn) (add 0 (c511 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c855 : Cut (flags t) 131104 33563648 := propagate (add 4 (c853 h st hn) (add 11 (c850 h st hn) (add 6 (c60 h st) (add 12 (c61 h st) (add 26 (c843 h st hn) (add 19 (c816 h st) (add 27 (c223 h) (add 20 (c66 h st) (add 18 (c848 h st hn) (add 33 (c761 h st hn) (add 2 (c82 h st) (add 9 (c81 h st) (add 34 (c16 h) (add 0 (c854 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c856 : Cut (flags t) 17281714784 8724952084 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c524 hn) (add 0 (c525 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c857 : Cut (flags t) 101845600 25904821268 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c184 hn) (add 0 (c185 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c858 : Cut (flags t) 101845600 8724952084 := propagate (add 34 (c856 h st hn) (add 0 (c857 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c859 : Cut (flags t) 131104 9216 := propagate (add 6 (c60 h st) (add 12 (c61 h st) (add 26 (c843 h st hn) (add 19 (c816 h st) (add 27 (c223 h) (add 20 (c66 h st) (add 18 (c848 h st hn) (add 33 (c761 h st hn) (add 2 (c82 h st) (add 9 (c81 h st) (add 11 (c850 h st hn) (add 4 (c853 h st hn) (add 25 (c855 h st hn) (add 0 (c858 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c860 : Cut (flags t) 32 9216 := propagate (add 3 (c729 h st) (add 18 (c848 h st hn) (add 26 (c843 h st hn) (add 19 (c816 h st) (add 6 (c60 h st) (add 12 (c61 h st) (add 27 (c223 h) (add 17 (c859 h st hn) (add 25 (c9 h) (add 0 (c179 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c861 : Cut (flags t) 68161136 25938505732 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c142 hn) (add 0 (c143 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c862 : Cut (flags t) 32 134356992 := propagate (add 26 (c843 h st hn) (add 20 (c819 h st) (add 19 (c816 h st) (add 18 (c848 h st hn) (add 33 (c297 h) (add 10 (c860 h st hn) (add 25 (c650 h st) (add 6 (c60 h st) (add 12 (c61 h st) (add 34 (c655 h st) (add 4 (c16 h) (add 11 (c17 h) (add 9 (c77 h st) (add 2 (c78 h st) (add 0 (c861 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c863 : Cut (flags t) 2592 139264 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 27 (c862 h st hn) (add 26 (c843 h st hn) (add 20 (c819 h st) (add 19 (c816 h st) (add 18 (c848 h st hn) (add 33 (c297 h) (add 10 (c860 h st hn) (add 25 (c650 h st) (add 6 (c60 h st) (add 12 (c61 h st) (add 4 (c73 h st) (add 1 (c414 h) (add 34 (c603 h) (add 2 (c78 h st) (add 0 (c258 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c864 : Cut (flags t) 544 139264 := propagate (add 27 (c862 h st hn) (add 26 (c843 h st hn) (add 20 (c819 h st) (add 19 (c816 h st) (add 18 (c848 h st hn) (add 33 (c297 h) (add 10 (c860 h st hn) (add 25 (c650 h st) (add 6 (c60 h st) (add 11 (c863 h st hn) (add 4 (c14 h) (add 34 (c281 h) (add 1 (c508 h) (add 0 (c557 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c865 : Cut (flags t) 32 139264 := propagate (add 18 (c848 h st hn) (add 26 (c843 h st hn) (add 19 (c816 h st) (add 9 (c864 h st hn) (add 2 (c76 h st) (add 0 (c1 h) (nil (flags t)))))))) (by decide +kernel)
include h st in
private theorem c866 : Cut (flags t) 132096 262160 := propagate (add 3 (c729 h st) (add 11 (c651 h st) (add 0 (c70 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c867 : Cut (flags t) 96 8192 := propagate (add 3 (c729 h st) (add 12 (c61 h st) (add 26 (c843 h st hn) (add 19 (c816 h st) (add 18 (c848 h st hn) (add 10 (c860 h st hn) (add 25 (c650 h st) (add 17 (c865 h st hn) (add 4 (c866 h st) (add 9 (c77 h st) (add 2 (c78 h st) (add 11 (c357 h) (add 1 (c105 h) (add 27 (c224 h) (add 20 (c150 h) (add 0 (c66 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c868 : Cut (flags t) 32 8192 := propagate (add 6 (c60 h st) (add 0 (c867 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c869 : Cut (flags t) 132672 798720 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 25 (c650 h st) (add 11 (c357 h) (add 4 (c866 h st) (add 5 (c868 h st hn) (add 2 (c78 h st) (add 1 (c105 h) (add 33 (c236 h) (add 26 (c20 h) (add 20 (c316 h) (add 27 (c452 h) (add 0 (c738 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c870 : Cut (flags t) 132672 274432 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 25 (c650 h st) (add 11 (c357 h) (add 4 (c866 h st) (add 5 (c868 h st hn) (add 2 (c78 h st) (add 1 (c105 h) (add 33 (c236 h) (add 34 (c33 h) (add 19 (c869 h st hn) (add 20 (c7 h) (add 27 (c392 h) (add 0 (c28 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c871 : Cut (flags t) 132672 270336 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 5 (c868 h st hn) (add 25 (c650 h st) (add 4 (c866 h st) (add 11 (c357 h) (add 12 (c870 h st hn) (add 19 (c188 h) (add 1 (c145 h) (add 2 (c105 h) (add 33 (c146 h) (add 20 (c283 h) (add 34 (c564 h) (add 0 (c351 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c872 : Cut (flags t) 8589941248 1056768 := propagate (add 41 (c700 h st hn) (add 34 (c564 h) (add 0 (c351 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c873 : Cut (flags t) 137808 1318912 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 19 (c188 h) (add 25 (c116 h) (add 10 (c871 h st hn) (add 5 (c868 h st hn) (add 33 (c872 h st hn) (add 2 (c146 h) (add 34 (c516 h) (add 26 (c23 h) (add 1 (c144 h) (add 27 (c28 h) (add 0 (c225 hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c874 : Cut (flags t) 137808 8590204928 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 25 (c116 h) (add 10 (c871 h st hn) (add 20 (c873 h st hn) (add 27 (c719 h) (add 26 (c11 h) (add 19 (c188 h) (add 5 (c868 h st hn) (add 2 (c146 h) (add 34 (c516 h) (add 1 (c144 h) (add 0 (c153 hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c875 : Cut (flags t) 137808 270336 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 25 (c116 h) (add 10 (c871 h st hn) (add 20 (c873 h st hn) (add 27 (c719 h) (add 26 (c11 h) (add 33 (c874 h st hn) (add 34 (c564 h) (add 0 (c341 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c876 : Cut (flags t) 0 529440 := propagate (add 41 (c700 h st hn) (add 33 (c21 h) (add 0 (c745 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c877 : Cut (flags t) 8590592594 17281856548 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 27 (c391 hn) (add 0 (c28 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c878 : Cut (flags t) 133712 270336 := propagate (add 10 (c871 h st hn) (add 5 (c868 h st hn) (add 25 (c116 h) (add 12 (c875 h st hn) (add 2 (c78 h st) (add 19 (c876 h st hn) (add 1 (c125 h) (add 20 (c7 h) (add 33 (c236 h) (add 34 (c33 h) (add 26 (c310 h) (add 0 (c877 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c879 : Cut (flags t) 8590068288 17180143620 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 5 (c868 h st hn) (add 4 (c878 h st hn) (add 25 (c294 h) (add 10 (c871 h st hn) (add 26 (c298 h) (add 27 (c11 h) (add 19 (c876 h st hn) (add 20 (c7 h) (add 1 (c125 h) (add 0 (c389 hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c880 : Cut (flags t) 8590068288 17180143616 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 5 (c868 h st hn) (add 4 (c878 h st hn) (add 25 (c294 h) (add 10 (c871 h st hn) (add 26 (c298 h) (add 27 (c11 h) (add 19 (c876 h st hn) (add 20 (c7 h) (add 2 (c879 h st hn) (add 1 (c349 h) (add 0 (c390 hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c881 : Cut (flags t) 8590068292 274432 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 34 (c880 h st hn) (add 5 (c868 h st hn) (add 4 (c878 h st hn) (add 25 (c294 h) (add 10 (c871 h st hn) (add 26 (c298 h) (add 27 (c11 h) (add 19 (c876 h st hn) (add 20 (c7 h) (add 1 (c349 h) (add 0 (c597 hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c882 : Cut (flags t) 8590068288 274432 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 5 (c868 h st hn) (add 10 (c871 h st hn) (add 19 (c876 h st hn) (add 20 (c7 h) (add 4 (c878 h st hn) (add 26 (c298 h) (add 25 (c294 h) (add 27 (c11 h) (add 34 (c880 h st hn) (add 2 (c881 h st hn) (add 1 (c125 h) (add 0 (c596 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c883 : Cut (flags t) 133696 274432 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 4 (c878 h st hn) (add 10 (c871 h st hn) (add 5 (c868 h st hn) (add 19 (c876 h st hn) (add 33 (c882 h st hn) (add 26 (c22 h) (add 25 (c181 h) (add 0 (c130 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c884 : Cut (flags t) 17247115842 8625333300 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 27 (c483 hn) (add 0 (c536 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c885 : Cut (flags t) 133696 8591253508 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 4 (c878 h st hn) (add 5 (c868 h st hn) (add 12 (c883 h st hn) (add 19 (c188 h) (add 26 (c23 h) (add 25 (c181 h) (add 34 (c16 h) (add 10 (c871 h st hn) (add 1 (c144 h) (add 0 (c884 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c886 : Cut (flags t) 17247115844 8625333298 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 27 (c484 hn) (add 0 (c537 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c887 : Cut (flags t) 133696 8591253504 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 4 (c878 h st hn) (add 5 (c868 h st hn) (add 12 (c883 h st hn) (add 19 (c188 h) (add 26 (c23 h) (add 25 (c181 h) (add 34 (c16 h) (add 10 (c871 h st hn) (add 2 (c885 h st hn) (add 1 (c349 h) (add 0 (c886 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c888 : Cut (flags t) 133696 8590204928 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 12 (c883 h st hn) (add 19 (c188 h) (add 4 (c878 h st hn) (add 5 (c868 h st hn) (add 26 (c23 h) (add 25 (c181 h) (add 34 (c16 h) (add 20 (c887 h st hn) (add 2 (c518 h) (add 1 (c517 h) (add 0 (c144 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c889 : Cut (flags t) 133696 270336 := propagate (add 3 (c729 h st) (add 10 (c871 h st hn) (add 5 (c868 h st hn) (add 4 (c878 h st hn) (add 12 (c883 h st hn) (add 33 (c888 h st hn) (add 26 (c298 h) (add 25 (c294 h) (add 0 (c371 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c890 : Cut (flags t) 8724288082 102509604 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 34 (c356 hn) (add 0 (c547 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c891 : Cut (flags t) 135744 67379200 := propagate (add 3 (c729 h st) (add 10 (c871 h st hn) (add 11 (c889 h st hn) (add 4 (c71 h st) (add 2 (c97 h st) (add 5 (c868 h st hn) (add 1 (c144 h) (add 33 (c482 h) (add 19 (c188 h) (add 25 (c180 h) (add 27 (c11 h) (add 20 (c719 h) (add 0 (c890 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c892 : Cut (flags t) 135744 1318912 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 26 (c891 h st hn) (add 10 (c871 h st hn) (add 11 (c889 h st hn) (add 4 (c71 h st) (add 2 (c97 h st) (add 5 (c868 h st hn) (add 1 (c144 h) (add 33 (c482 h) (add 19 (c188 h) (add 25 (c180 h) (add 27 (c738 h st hn) (add 34 (c485 h) (add 0 (c453 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c893 : Cut (flags t) 135744 270336 := propagate (add 3 (c729 h st) (add 10 (c871 h st hn) (add 11 (c889 h st hn) (add 4 (c71 h st) (add 2 (c97 h st) (add 5 (c868 h st hn) (add 33 (c482 h) (add 1 (c144 h) (add 26 (c891 h st hn) (add 20 (c892 h st hn) (add 34 (c281 h) (add 0 (c584 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c894 : Cut (flags t) 131648 270336 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 5 (c868 h st hn) (add 10 (c871 h st hn) (add 11 (c889 h st hn) (add 25 (c180 h) (add 4 (c71 h st) (add 2 (c97 h st) (add 12 (c893 h st hn) (add 19 (c876 h st hn) (add 20 (c7 h) (add 33 (c493 h) (add 1 (c125 h) (add 34 (c485 h) (add 26 (c336 h) (add 27 (c28 h) (add 0 (c386 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c895 : Cut (flags t) 8591119442 17415023140 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 19 (c280 hn) (add 0 (c289 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c896 : Cut (flags t) 8591119440 17415023140 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c895 h st hn) (add 19 (c112 h) (add 0 (c279 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c897 : Cut (flags t) 8590065744 67381248 := propagate (add 3 (c729 h st) (add 9 (c894 h st hn) (add 2 (c76 h st) (add 5 (c868 h st hn) (add 10 (c96 h st) (add 12 (c77 h st) (add 20 (c98 h st) (add 27 (c719 h) (add 25 (c116 h) (add 34 (c568 h) (add 0 (c896 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c898 : Cut (flags t) 8590065744 272384 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 9 (c894 h st hn) (add 2 (c76 h st) (add 5 (c868 h st hn) (add 10 (c96 h st) (add 12 (c77 h st) (add 20 (c98 h st) (add 26 (c897 h st hn) (add 19 (c310 h) (add 1 (c154 h) (add 34 (c100 h st) (add 0 (c585 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c899 : Cut (flags t) 131152 272384 := propagate (add 41 (c700 h st hn) (add 5 (c868 h st hn) (add 25 (c116 h) (add 33 (c898 h st hn) (add 34 (c516 h) (add 0 (c17 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c900 : Cut (flags t) 131136 272384 := propagate (add 3 (c729 h st) (add 4 (c899 h st hn) (add 10 (c651 h st) (add 0 (c71 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c901 : Cut (flags t) 34216002 25838233140 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 27 (c210 hn) (add 0 (c117 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c902 : Cut (flags t) 131136 25770074128 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 11 (c900 h st hn) (add 10 (c70 h st) (add 9 (c894 h st hn) (add 2 (c76 h st) (add 5 (c868 h st hn) (add 25 (c16 h) (add 26 (c181 h) (add 12 (c22 h) (add 19 (c23 h) (add 1 (c112 h) (add 20 (c109 h) (add 0 (c901 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c903 : Cut (flags t) 17214085186 8791533108 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 20 (c478 hn) (add 0 (c481 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c904 : Cut (flags t) 33685568 8590204944 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 34 (c902 h st hn) (add 11 (c900 h st hn) (add 10 (c70 h st) (add 9 (c894 h st hn) (add 2 (c76 h st) (add 5 (c868 h st hn) (add 27 (c49 h) (add 26 (c181 h) (add 12 (c22 h) (add 19 (c23 h) (add 1 (c112 h) (add 0 (c903 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c905 : Cut (flags t) 135232 8657313808 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 25 (c904 h st hn) (add 34 (c902 h st hn) (add 11 (c900 h st hn) (add 10 (c70 h st) (add 9 (c894 h st hn) (add 2 (c76 h st) (add 5 (c868 h st hn) (add 19 (c23 h) (add 27 (c11 h) (add 1 (c112 h) (add 20 (c719 h) (add 0 (c527 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c906 : Cut (flags t) 17248163904 8758502964 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c514 hn) (add 0 (c515 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c907 : Cut (flags t) 135232 8590204944 := propagate (add 3 (c729 h st) (add 25 (c904 h st hn) (add 34 (c902 h st hn) (add 11 (c900 h st hn) (add 10 (c70 h st) (add 9 (c894 h st hn) (add 2 (c76 h st) (add 5 (c868 h st hn) (add 26 (c905 h st hn) (add 19 (c130 h) (add 20 (c4 h) (add 27 (c719 h) (add 0 (c906 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c908 : Cut (flags t) 131136 8590204944 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 11 (c900 h st hn) (add 10 (c70 h st) (add 9 (c894 h st hn) (add 5 (c868 h st hn) (add 12 (c907 h st hn) (add 19 (c876 h st hn) (add 26 (c22 h) (add 0 (c129 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c909 : Cut (flags t) 25904678976 101987892 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c594 hn) (add 0 (c595 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c910 : Cut (flags t) 8724809792 17281857076 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c388 hn) (add 0 (c387 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c911 : Cut (flags t) 8724809792 101987892 := propagate (add 34 (c909 h st hn) (add 0 (c910 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c912 : Cut (flags t) 131136 270352 := propagate (add 3 (c729 h st) (add 11 (c900 h st hn) (add 9 (c894 h st hn) (add 2 (c76 h st) (add 5 (c868 h st hn) (add 10 (c70 h st) (add 33 (c908 h st hn) (add 26 (c298 h) (add 25 (c294 h) (add 12 (c371 h) (add 27 (c11 h) (add 19 (c876 h st hn) (add 20 (c719 h) (add 0 (c911 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c913 : Cut (flags t) 68294736 8758502950 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 34 (c151 hn) (add 0 (c516 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c914 : Cut (flags t) 131136 271360 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 9 (c894 h st hn) (add 4 (c912 h st hn) (add 12 (c77 h st) (add 25 (c116 h) (add 11 (c900 h st hn) (add 2 (c76 h st) (add 5 (c868 h st hn) (add 1 (c152 h) (add 19 (c112 h) (add 20 (c4 h) (add 33 (c282 h) (add 26 (c23 h) (add 27 (c719 h) (add 0 (c913 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c915 : Cut (flags t) 67116032 17179877376 := propagate (add 41 (c700 h st hn) (add 27 (c245 h) (add 0 (c155 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c916 : Cut (flags t) 662610 25871786532 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 27 (c190 hn) (add 0 (c28 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c917 : Cut (flags t) 131136 8590204928 := propagate (add 41 (c700 h st hn) (add 10 (c914 h st hn) (add 9 (c894 h st hn) (add 4 (c912 h st hn) (add 12 (c77 h st) (add 25 (c116 h) (add 11 (c900 h st hn) (add 2 (c76 h st) (add 5 (c868 h st hn) (add 34 (c516 h) (add 26 (c915 h st hn) (add 19 (c23 h) (add 1 (c112 h) (add 20 (c109 h) (add 0 (c916 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c918 : Cut (flags t) 131136 270336 := propagate (add 41 (c700 h st hn) (add 5 (c868 h st hn) (add 9 (c894 h st hn) (add 2 (c76 h st) (add 11 (c900 h st hn) (add 4 (c912 h st hn) (add 12 (c77 h st) (add 10 (c914 h st hn) (add 33 (c917 h st hn) (add 19 (c282 h) (add 34 (c564 h) (add 1 (c112 h) (add 27 (c286 h) (add 0 (c393 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c919 : Cut (flags t) 8591514690 33685504 := propagate (add 3 (c729 h st) (add 26 (c36 h) (add 27 (c434 h) (add 0 (c12 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c920 : Cut (flags t) 8590988368 134356992 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 25 (c116 h) (add 26 (c12 h) (add 34 (c509 h) (add 0 (c345 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c921 : Cut (flags t) 8725730386 101067300 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 34 (c433 hn) (add 0 (c607 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c922 : Cut (flags t) 8589935696 270848 := propagate (add 25 (c116 h) (add 17 (c918 h st hn) (add 5 (c868 h st hn) (add 2 (c76 h st) (add 20 (c2 h) (add 12 (c77 h st) (add 19 (c1 h) (add 1 (c112 h) (add 11 (c919 h st) (add 27 (c920 h st hn) (add 26 (c245 h) (add 0 (c921 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c923 : Cut (flags t) 8589940304 393252 := propagate (add 3 (c729 h st) (add 25 (c116 h) (add 19 (c188 h) (add 26 (c297 h) (add 27 (c12 h) (add 20 (c5 h) (add 1 (c144 h) (add 11 (c414 h) (add 34 (c604 h) (add 0 (c281 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c924 : Cut (flags t) 8590988368 270336 := propagate (add 3 (c729 h st) (add 9 (c922 h st hn) (add 5 (c868 h st hn) (add 17 (c918 h st hn) (add 2 (c923 h st) (add 1 (c349 h) (add 25 (c116 h) (add 19 (c188 h) (add 26 (c297 h) (add 27 (c12 h) (add 11 (c416 h) (add 34 (c281 h) (add 0 (c508 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c925 : Cut (flags t) 8589939792 270336 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 9 (c922 h st hn) (add 25 (c116 h) (add 17 (c918 h st hn) (add 5 (c868 h st hn) (add 19 (c188 h) (add 26 (c297 h) (add 27 (c12 h) (add 2 (c923 h st) (add 1 (c349 h) (add 20 (c924 h st hn) (add 11 (c872 h st hn) (add 34 (c587 h) (add 0 (c350 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c926 : Cut (flags t) 8724678226 17214879780 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 26 (c462 hn) (add 0 (c379 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c927 : Cut (flags t) 8724680274 17214877732 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 26 (c382 hn) (add 0 (c463 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c928 : Cut (flags t) 8724678226 17214877732 := propagate (add 11 (c926 h st hn) (add 0 (c927 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c929 : Cut (flags t) 8589934592 921632 := propagate (add 41 (c700 h st hn) (add 26 (c20 h) (add 0 (c297 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c930 : Cut (flags t) 8589935696 270336 := propagate (add 41 (c700 h st hn) (add 25 (c116 h) (add 17 (c918 h st hn) (add 5 (c868 h st hn) (add 9 (c922 h st hn) (add 12 (c925 h st hn) (add 2 (c78 h st) (add 19 (c929 h st hn) (add 20 (c7 h) (add 1 (c125 h) (add 34 (c485 h) (add 27 (c28 h) (add 0 (c928 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c931 : Cut (flags t) 2576 8589946880 := propagate (add 41 (c700 h st hn) (add 5 (c868 h st hn) (add 2 (c78 h st) (add 19 (c21 h) (add 1 (c236 h) (add 0 (c125 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c932 : Cut (flags t) 3600 25769811968 := propagate (add 41 (c700 h st hn) (add 5 (c868 h st hn) (add 12 (c931 h st hn) (add 19 (c188 h) (add 26 (c915 h st hn) (add 0 (c23 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c933 : Cut (flags t) 1104 270336 := propagate (add 41 (c700 h st hn) (add 25 (c116 h) (add 17 (c918 h st hn) (add 5 (c868 h st hn) (add 33 (c930 h st hn) (add 34 (c516 h) (add 11 (c17 h) (add 9 (c932 h st hn) (add 2 (c76 h st) (add 20 (c2 h) (add 19 (c1 h) (add 0 (c109 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c934 : Cut (flags t) 0 25770197504 := propagate (add 2 (c76 h st) (add 20 (c2 h) (add 19 (c1 h) (add 0 (c109 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c935 : Cut (flags t) 4176 8590328864 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 25 (c116 h) (add 34 (c516 h) (add 11 (c17 h) (add 9 (c934 h st) (add 19 (c188 h) (add 1 (c259 h) (add 2 (c146 h) (add 0 (c144 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c936 : Cut (flags t) 80 270336 := propagate (add 3 (c729 h st) (add 17 (c918 h st hn) (add 5 (c868 h st hn) (add 25 (c116 h) (add 10 (c933 h st hn) (add 12 (c767 h st) (add 33 (c935 h st hn) (add 19 (c750 h st) (add 9 (c188 h) (add 2 (c76 h st) (add 11 (c96 h st) (add 1 (c152 h) (add 0 (c112 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c937 : Cut (flags t) 8725730368 48 := propagate (add 11 (c651 h st) (add 1 (c285 h) (add 0 (c434 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c938 : Cut (flags t) 8725728322 101069364 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 34 (c430 hn) (add 0 (c535 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c939 : Cut (flags t) 8725728320 101069366 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 34 (c606 hn) (add 0 (c429 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c940 : Cut (flags t) 8725728320 101069364 := propagate (add 1 (c938 h st hn) (add 0 (c939 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c941 : Cut (flags t) 8589934656 270848 := propagate (add 3 (c729 h st) (add 4 (c936 h st hn) (add 5 (c868 h st hn) (add 25 (c294 h) (add 17 (c918 h st hn) (add 26 (c298 h) (add 10 (c8 h) (add 11 (c651 h st) (add 27 (c12 h) (add 2 (c76 h st) (add 20 (c2 h) (add 19 (c1 h) (add 12 (c937 h st) (add 0 (c940 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c942 : Cut (flags t) 8590458944 270340 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 5 (c868 h st hn) (add 4 (c936 h st hn) (add 25 (c294 h) (add 17 (c918 h st hn) (add 26 (c298 h) (add 27 (c12 h) (add 9 (c941 h st hn) (add 20 (c7 h) (add 34 (c593 h) (add 12 (c188 h) (add 10 (c8 h) (add 11 (c651 h st) (add 1 (c125 h) (add 0 (c380 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c943 : Cut (flags t) 8590458944 270336 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 9 (c941 h st hn) (add 4 (c936 h st hn) (add 5 (c868 h st hn) (add 25 (c294 h) (add 17 (c918 h st hn) (add 26 (c298 h) (add 10 (c8 h) (add 11 (c651 h st) (add 27 (c12 h) (add 12 (c188 h) (add 20 (c7 h) (add 34 (c593 h) (add 2 (c942 h st hn) (add 1 (c349 h) (add 0 (c381 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c944 : Cut (flags t) 8589934656 270336 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 4 (c936 h st hn) (add 17 (c918 h st hn) (add 5 (c868 h st hn) (add 26 (c298 h) (add 25 (c294 h) (add 10 (c8 h) (add 11 (c651 h st) (add 9 (c941 h st hn) (add 19 (c943 h st hn) (add 12 (c20 h) (add 1 (c285 h) (add 0 (c145 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c945 : Cut (flags t) 576 8590852144 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 12 (c21 h) (add 26 (c23 h) (add 11 (c482 h) (add 25 (c181 h) (add 10 (c73 h st) (add 34 (c16 h) (add 27 (c9 h) (add 20 (c593 h) (add 2 (c559 h) (add 1 (c558 h) (add 0 (c144 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c946 : Cut (flags t) 576 270336 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 33 (c944 h st hn) (add 4 (c936 h st hn) (add 17 (c918 h st hn) (add 5 (c868 h st hn) (add 19 (c945 h st hn) (add 12 (c188 h) (add 11 (c493 h) (add 26 (c22 h) (add 10 (c73 h st) (add 25 (c181 h) (add 27 (c223 h) (add 0 (c9 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c947 : Cut (flags t) 64 33825792 := propagate (add 3 (c729 h st) (add 9 (c946 h st hn) (add 17 (c918 h st hn) (add 2 (c76 h st) (add 19 (c1 h) (add 33 (c944 h st hn) (add 34 (c934 h st) (add 20 (c2 h) (add 4 (c936 h st hn) (add 5 (c868 h st hn) (add 11 (c14 h) (add 12 (c767 h st) (add 27 (c9 h) (add 26 (c8 h) (add 1 (c112 h) (add 0 (c561 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c948 : Cut (flags t) 64 271360 := propagate (add 3 (c729 h st) (add 17 (c918 h st hn) (add 33 (c944 h st hn) (add 9 (c946 h st hn) (add 34 (c934 h st) (add 4 (c936 h st hn) (add 5 (c868 h st hn) (add 25 (c947 h st hn) (add 27 (c49 h) (add 26 (c181 h) (add 0 (c10 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c949 : Cut (flags t) 64 270336 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 5 (c868 h st hn) (add 17 (c918 h st hn) (add 4 (c936 h st hn) (add 33 (c944 h st hn) (add 9 (c946 h st hn) (add 2 (c76 h st) (add 34 (c934 h st) (add 19 (c1 h) (add 10 (c948 h st hn) (add 25 (c650 h st) (add 11 (c651 h st) (add 26 (c73 h st) (add 12 (c22 h) (add 27 (c12 h) (add 1 (c112 h) (add 0 (c529 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c950 : Cut (flags t) 17314090048 8657043488 := propagate (add 41 (c700 h st hn) (add 12 (c22 h) (add 19 (c23 h) (add 1 (c529 h) (add 9 (c188 h) (add 2 (c112 h) (add 0 (c76 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c951 : Cut (flags t) 17180132416 67239984 := propagate (add 3 (c729 h st) (add 25 (c650 h st) (add 27 (c12 h) (add 11 (c651 h st) (add 33 (c950 h st hn) (add 19 (c412 h) (add 12 (c564 h) (add 0 (c711 h st hn) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c952 : Cut (flags t) 8589935680 67248144 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 5 (c868 h st hn) (add 18 (c949 h st hn) (add 34 (c951 h st hn) (add 25 (c650 h st) (add 27 (c12 h) (add 11 (c651 h st) (add 19 (c412 h) (add 12 (c711 h st hn) (add 20 (c372 h) (add 1 (c285 h) (add 9 (c145 h) (add 2 (c76 h st) (add 0 (c424 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c953 : Cut (flags t) 135011394 25870606900 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 20 (c193 hn) (add 0 (c208 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c954 : Cut (flags t) 1088 67248144 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 11 (c651 h st) (add 25 (c650 h st) (add 18 (c949 h st hn) (add 5 (c868 h st hn) (add 27 (c12 h) (add 34 (c951 h st hn) (add 33 (c952 h st hn) (add 12 (c22 h) (add 19 (c23 h) (add 9 (c188 h) (add 2 (c76 h st) (add 1 (c112 h) (add 0 (c953 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c955 : Cut (flags t) 202116162 25803502132 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 20 (c242 hn) (add 0 (c270 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c956 : Cut (flags t) 134221378 17179877376 := propagate (add 18 (c949 h st hn) (add 20 (c414 h) (add 0 (c231 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c957 : Cut (flags t) 134218818 17180008464 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 5 (c868 h st hn) (add 26 (c954 h st hn) (add 33 (c298 h) (add 12 (c245 h) (add 19 (c21 h) (add 11 (c651 h st) (add 25 (c650 h st) (add 18 (c949 h st hn) (add 9 (c956 h st hn) (add 2 (c76 h st) (add 0 (c955 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c958 : Cut (flags t) 202116160 25803502134 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 20 (c269 hn) (add 0 (c241 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c959 : Cut (flags t) 134218816 17180008468 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c957 h st hn) (add 5 (c868 h st hn) (add 26 (c954 h st hn) (add 33 (c298 h) (add 12 (c245 h) (add 19 (c21 h) (add 11 (c651 h st) (add 25 (c650 h st) (add 18 (c949 h st hn) (add 9 (c125 h) (add 0 (c958 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c960 : Cut (flags t) 134218816 17180008464 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 5 (c868 h st hn) (add 26 (c954 h st hn) (add 33 (c298 h) (add 12 (c245 h) (add 19 (c21 h) (add 11 (c651 h st) (add 18 (c949 h st hn) (add 2 (c959 h st hn) (add 9 (c76 h st) (add 20 (c231 h) (add 0 (c7 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c961 : Cut (flags t) 17381985348 0 := propagate (add 9 (c76 h st) (add 0 (c546 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c962 : Cut (flags t) 17381985856 32 := propagate (add 2 (c961 h st) (add 1 (c125 h) (add 0 (c545 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c963 : Cut (flags t) 17381985344 8624681524 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 1 (c543 hn) (add 0 (c544 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c964 : Cut (flags t) 134218816 139280 := propagate (add 3 (c729 h st) (add 41 (c700 h st hn) (add 5 (c868 h st hn) (add 26 (c954 h st hn) (add 33 (c298 h) (add 11 (c651 h st) (add 25 (c650 h st) (add 18 (c949 h st hn) (add 12 (c245 h) (add 19 (c21 h) (add 34 (c960 h st hn) (add 20 (c560 h) (add 2 (c961 h st) (add 9 (c962 h st) (add 0 (c963 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c965 : Cut (flags t) 0 118 := propagate (add 3 (c729 h st) (add 0 (c0 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c966 : Cut (flags t) 0 100795392 := propagate (add 3 (c729 h st) (add 0 (c8 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c967 : Cut (flags t) 0 167904256 := propagate (add 3 (c729 h st) (add 0 (c9 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c968 : Cut (flags t) 0 201458688 := propagate (add 3 (c729 h st) (add 0 (c10 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c969 : Cut (flags t) 0 234882048 := propagate (add 3 (c729 h st) (add 0 (c11 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c970 : Cut (flags t) 0 235012096 := propagate (add 3 (c729 h st) (add 0 (c12 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c971 : Cut (flags t) 0 67637280 := propagate (add 41 (c700 h st hn) (add 0 (c20 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c972 : Cut (flags t) 0 8590463008 := propagate (add 41 (c700 h st hn) (add 0 (c21 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c973 : Cut (flags t) 0 8657047584 := propagate (add 41 (c700 h st hn) (add 0 (c22 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c974 : Cut (flags t) 0 8657567776 := propagate (add 41 (c700 h st hn) (add 0 (c23 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c975 : Cut (flags t) 0 8657571840 := propagate (add 41 (c700 h st hn) (add 0 (c24 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c976 : Cut (flags t) 0 17314095168 := propagate (add 41 (c700 h st hn) (add 0 (c26 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c977 : Cut (flags t) 0 17315135552 := propagate (add 41 (c700 h st hn) (add 0 (c27 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c978 : Cut (flags t) 0 17315143680 := propagate (add 41 (c700 h st hn) (add 0 (c28 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c979 : Cut (flags t) 131072 265232 := propagate (add 3 (c729 h st) (add 0 (c71 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c980 : Cut (flags t) 67505152 8589934608 := propagate (add 3 (c729 h st) (add 0 (c72 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c981 : Cut (flags t) 67111936 8590327824 := propagate (add 3 (c729 h st) (add 0 (c73 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c982 : Cut (flags t) 67502080 8589937680 := propagate (add 3 (c729 h st) (add 0 (c74 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c983 : Cut (flags t) 142964 528384 := propagate (add 3 (c729 h st) (add 0 (c87 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c984 : Cut (flags t) 142448 528900 := propagate (add 3 (c729 h st) (add 0 (c88 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c985 : Cut (flags t) 136272 1059364 := propagate (add 3 (c729 h st) (add 0 (c98 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c986 : Cut (flags t) 398416 535076 := propagate (add 3 (c729 h st) (add 0 (c99 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c987 : Cut (flags t) 666736 26006000134 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c103 hn) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c988 : Cut (flags t) 132608 6 := propagate (add 3 (c729 h st) (add 0 (c105 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c989 : Cut (flags t) 1971282 26004695588 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c113 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c990 : Cut (flags t) 67120756 25939546114 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c118 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c991 : Cut (flags t) 67250800 25939416070 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c119 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c992 : Cut (flags t) 67380848 25939286022 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c120 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c993 : Cut (flags t) 67380850 25939286020 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c121 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c994 : Cut (flags t) 67645012 25939021858 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c126 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c995 : Cut (flags t) 67645040 25939021830 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c127 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c996 : Cut (flags t) 67905106 25938761764 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c131 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c997 : Cut (flags t) 67905136 25938761734 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c132 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c998 : Cut (flags t) 67906624 25938760246 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c134 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c999 : Cut (flags t) 8258 1053220 := propagate (add 41 (c700 h st hn) (add 0 (c135 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1000 : Cut (flags t) 67906640 25938760230 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c136 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1001 : Cut (flags t) 67906656 25938760214 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c137 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1002 : Cut (flags t) 67906658 25938760212 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c138 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1003 : Cut (flags t) 67906672 25938760198 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c139 hn) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c1004 : Cut (flags t) 2066 33818116 := propagate (add 3 (c729 h st) (add 0 (c152 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c1005 : Cut (flags t) 67113984 34 := propagate (add 3 (c729 h st) (add 0 (c154 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1006 : Cut (flags t) 68430944 25938235926 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c161 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1007 : Cut (flags t) 68430946 25938235924 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c162 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1008 : Cut (flags t) 68430960 25938235910 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c163 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1009 : Cut (flags t) 68556864 25938110006 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c166 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1010 : Cut (flags t) 68556866 25938110004 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c167 hn) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c1011 : Cut (flags t) 8258 134218752 := propagate (add 3 (c729 h st) (add 0 (c170 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1012 : Cut (flags t) 68947008 25937719862 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c171 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1013 : Cut (flags t) 68947010 25937719860 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c172 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1014 : Cut (flags t) 68955200 25937711670 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c175 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1015 : Cut (flags t) 68955216 25937711654 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c177 hn) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c1016 : Cut (flags t) 100663296 48 := propagate (add 3 (c729 h st) (add 0 (c181 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1017 : Cut (flags t) 101853280 25904813590 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c186 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1018 : Cut (flags t) 134228992 8657047552 := propagate (add 41 (c700 h st hn) (add 0 (c189 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1019 : Cut (flags t) 134883952 25871782918 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c191 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1020 : Cut (flags t) 135009362 25871657508 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c192 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1021 : Cut (flags t) 135011410 25871655460 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c194 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1022 : Cut (flags t) 135141442 25871525428 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c196 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1023 : Cut (flags t) 135141458 25871525412 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c197 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1024 : Cut (flags t) 136057938 25870608932 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c207 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1025 : Cut (flags t) 168437856 25838229014 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c211 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1026 : Cut (flags t) 168437858 25838229012 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c212 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1027 : Cut (flags t) 168438368 25838228502 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c213 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1028 : Cut (flags t) 201468528 25805198342 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c226 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1029 : Cut (flags t) 201726016 25804940854 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c229 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1030 : Cut (flags t) 201726018 25804940852 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c230 hn) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c1031 : Cut (flags t) 201326592 96 := propagate (add 3 (c729 h st) (add 0 (c237 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1032 : Cut (flags t) 201861716 25804805154 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c238 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1033 : Cut (flags t) 201861744 25804805126 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c239 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1034 : Cut (flags t) 202114642 25804552228 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c240 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1035 : Cut (flags t) 202119234 25804547636 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c243 hn) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c1036 : Cut (flags t) 264210 33686528 := propagate (add 3 (c729 h st) (add 0 (c244 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1037 : Cut (flags t) 202643520 25804023350 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c263 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1038 : Cut (flags t) 202643522 25804023348 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c264 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1039 : Cut (flags t) 8590601296 17416065574 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c276 hn) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c1040 : Cut (flags t) 8589934704 234881024 := propagate (add 3 (c729 h st) (add 0 (c277 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1041 : Cut (flags t) 8589941760 17314095104 := propagate (add 41 (c700 h st hn) (add 0 (c286 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1042 : Cut (flags t) 8591387744 17415279126 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c287 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1043 : Cut (flags t) 8591649872 17415016998 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c290 hn) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c1044 : Cut (flags t) 8623489024 48 := propagate (add 3 (c729 h st) (add 0 (c294 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1045 : Cut (flags t) 8625203296 17381463574 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c296 hn) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c1046 : Cut (flags t) 8657043456 48 := propagate (add 3 (c729 h st) (add 0 (c298 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1047 : Cut (flags t) 8657315408 17349351462 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c304 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1048 : Cut (flags t) 8770 528416 := propagate (add 41 (c700 h st hn) (add 0 (c305 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1049 : Cut (flags t) 8657317456 17349349414 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c306 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1050 : Cut (flags t) 8658234386 17348432484 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c320 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1051 : Cut (flags t) 8658234448 17348432422 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c321 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1052 : Cut (flags t) 8658355792 17348311078 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c322 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1053 : Cut (flags t) 8658355794 17348311076 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c323 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1054 : Cut (flags t) 8658357840 17348309030 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c326 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1055 : Cut (flags t) 8658363410 17348303460 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c331 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1056 : Cut (flags t) 8658365458 17348301412 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c332 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1057 : Cut (flags t) 8658365520 17348301350 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c333 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1058 : Cut (flags t) 8658365536 17348301334 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c334 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1059 : Cut (flags t) 8657049600 17314095104 := propagate (add 41 (c700 h st hn) (add 0 (c341 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1060 : Cut (flags t) 8658494482 17348172388 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c342 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1061 : Cut (flags t) 8657048576 17314095104 := propagate (add 41 (c700 h st hn) (add 0 (c345 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1062 : Cut (flags t) 8658627664 17348039206 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c346 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1063 : Cut (flags t) 134227456 67637248 := propagate (add 41 (c700 h st hn) (add 0 (c352 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1064 : Cut (flags t) 8724420178 17282246692 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c363 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1065 : Cut (flags t) 8724550210 17282116660 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c368 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1066 : Cut (flags t) 8724550226 17282116644 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c369 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1067 : Cut (flags t) 8590202880 17180925952 := propagate (add 41 (c700 h st hn) (add 0 (c372 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1068 : Cut (flags t) 134358016 67637248 := propagate (add 41 (c700 h st hn) (add 0 (c378 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c1069 : Cut (flags t) 134226944 66 := propagate (add 3 (c729 h st) (add 0 (c383 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1070 : Cut (flags t) 8724815888 17281850982 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c394 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1071 : Cut (flags t) 8724815890 17281850980 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c395 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1072 : Cut (flags t) 8724817922 17281848948 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c396 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1073 : Cut (flags t) 8724817936 17281848934 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c397 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1074 : Cut (flags t) 8724817984 17281848886 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c398 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1075 : Cut (flags t) 8724818000 17281848870 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c399 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1076 : Cut (flags t) 8724818016 17281848854 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c400 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1077 : Cut (flags t) 8724818018 17281848852 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c401 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1078 : Cut (flags t) 8724818434 17281848436 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c402 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1079 : Cut (flags t) 8724818436 17281848434 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c403 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1080 : Cut (flags t) 8724818450 17281848420 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c404 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1081 : Cut (flags t) 8724818962 17281847908 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c409 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1082 : Cut (flags t) 8724819024 17281847846 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c410 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1083 : Cut (flags t) 8725468242 17281198628 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c422 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1084 : Cut (flags t) 8725470288 17281196582 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c425 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1085 : Cut (flags t) 135275520 67637248 := propagate (add 41 (c700 h st hn) (add 0 (c427 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1086 : Cut (flags t) 8725736512 17280930358 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c435 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1087 : Cut (flags t) 8725736528 17280930342 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c436 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1088 : Cut (flags t) 8792573520 17214093350 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c466 hn) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c1089 : Cut (flags t) 924672 52 := propagate (add 3 (c729 h st) (add 0 (c475 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1090 : Cut (flags t) 17179880448 8657047552 := propagate (add 41 (c700 h st hn) (add 0 (c476 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1091 : Cut (flags t) 17213433856 8657047552 := propagate (add 41 (c700 h st hn) (add 0 (c480 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c1092 : Cut (flags t) 17180131408 167903232 := propagate (add 3 (c729 h st) (add 0 (c487 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1093 : Cut (flags t) 17247377472 8759289398 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c488 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1094 : Cut (flags t) 17247377474 8759289396 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c489 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1095 : Cut (flags t) 17247377986 8759288884 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c490 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1096 : Cut (flags t) 17247514132 8759152738 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c494 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1097 : Cut (flags t) 17247767616 8758899254 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c495 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1098 : Cut (flags t) 17247767618 8758899252 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c496 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1099 : Cut (flags t) 17247768130 8758898740 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c497 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1100 : Cut (flags t) 17247768132 8758898738 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c498 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1101 : Cut (flags t) 67638272 135274496 := propagate (add 41 (c700 h st hn) (add 0 (c499 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1102 : Cut (flags t) 17247773714 8758893156 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c500 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1103 : Cut (flags t) 17247774226 8758892644 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c501 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1104 : Cut (flags t) 17247775746 8758891124 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c503 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1105 : Cut (flags t) 17247775760 8758891110 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c504 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1106 : Cut (flags t) 17247775808 8758891062 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c505 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1107 : Cut (flags t) 17247775840 8758891030 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c506 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1108 : Cut (flags t) 17179869264 8589934624 := propagate (add 41 (c700 h st hn) (add 0 (c516 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1109 : Cut (flags t) 17179879936 8590462976 := propagate (add 41 (c700 h st hn) (add 0 (c521 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1110 : Cut (flags t) 17315010626 8691656244 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c531 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1111 : Cut (flags t) 17381595200 8625071670 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c538 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1112 : Cut (flags t) 17381595202 8625071668 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c539 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1113 : Cut (flags t) 17381988418 8624678452 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c548 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1114 : Cut (flags t) 25770468368 236198502 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c566 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1115 : Cut (flags t) 25770468370 236198500 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c567 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1116 : Cut (flags t) 25837184530 169482340 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c570 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1117 : Cut (flags t) 25837315090 169351780 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c574 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1118 : Cut (flags t) 25837446674 169220196 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c576 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1119 : Cut (flags t) 25837446676 169220194 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c577 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1120 : Cut (flags t) 25838101522 168565348 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c586 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1121 : Cut (flags t) 25904685072 101981798 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c598 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1122 : Cut (flags t) 25904685074 101981796 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c599 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1123 : Cut (flags t) 25904685586 101981284 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c600 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1124 : Cut (flags t) 25904685588 101981282 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c601 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1125 : Cut (flags t) 25904686098 101980772 := propagate (add 41 (c700 h st hn) (add 3 (c729 h st) (add 0 (c602 hn) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c1126 : Cut (flags t) 67239970 792064 := propagate (add 3 (c729 h st) (add 0 (c712 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1127 : Cut (flags t) 17247767616 8758899252 := propagate (add 1 (c1098 h st hn) (add 0 (c1097 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1128 : Cut (flags t) 17247767616 8758898740 := propagate (add 9 (c1127 h st hn) (add 1 (c125 h) (add 0 (c1099 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1129 : Cut (flags t) 17247768132 8758898736 := propagate (add 1 (c1100 h st hn) (add 0 (c349 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1130 : Cut (flags t) 17247767616 8758898736 := propagate (add 2 (c1128 h st hn) (add 9 (c76 h st) (add 0 (c1129 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1131 : Cut (flags t) 17180394560 139280 := propagate (add 18 (c949 h st hn) (add 27 (c964 h st hn) (add 25 (c650 h st) (add 20 (c652 h) (add 5 (c868 h st hn) (add 26 (c954 h st hn) (add 33 (c1046 h st) (add 11 (c651 h st) (add 12 (c1101 h st hn) (add 0 (c1130 h st hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c1132 : Cut (flags t) 67111936 8590589984 := propagate (add 12 (c972 h st hn) (add 9 (c330 h) (add 1 (c1005 h st) (add 0 (c145 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1133 : Cut (flags t) 68947008 25937719860 := propagate (add 1 (c1013 h st hn) (add 0 (c1012 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1134 : Cut (flags t) 1088 139280 := propagate (add 18 (c949 h st hn) (add 5 (c868 h st hn) (add 25 (c650 h st) (add 11 (c651 h st) (add 26 (c954 h st hn) (add 33 (c1046 h st) (add 27 (c964 h st hn) (add 19 (c1132 h st hn) (add 34 (c1131 h st hn) (add 12 (c915 h st hn) (add 20 (c978 h st hn) (add 9 (c7 h) (add 2 (c76 h st) (add 0 (c1133 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1135 : Cut (flags t) 202119234 25803499060 := propagate (add 20 (c1035 h st hn) (add 0 (c271 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1136 : Cut (flags t) 67635264 17180008464 := propagate (add 10 (c1134 h st hn) (add 18 (c949 h st hn) (add 5 (c868 h st hn) (add 25 (c1016 h st) (add 33 (c1046 h st) (add 12 (c767 h st) (add 27 (c967 h st) (add 9 (c188 h) (add 2 (c76 h st) (add 1 (c112 h) (add 0 (c1135 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1137 : Cut (flags t) 524288 67241008 := propagate (add 25 (c966 h st) (add 12 (c216 h) (add 33 (c1044 h st) (add 0 (c973 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1138 : Cut (flags t) 524352 17180008464 := propagate (add 10 (c1134 h st hn) (add 5 (c868 h st hn) (add 26 (c1137 h st hn) (add 25 (c1016 h st) (add 33 (c1046 h st) (add 11 (c1136 h st hn) (add 0 (c15 h) (nil (flags t))))))))) (by decide +kernel)
include h st in
private theorem c1139 : Cut (flags t) 0 17180003376 := propagate (add 25 (c180 h) (add 26 (c966 h st) (add 33 (c15 h) (add 0 (c1046 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1140 : Cut (flags t) 202643520 25804023348 := propagate (add 1 (c1038 h st hn) (add 0 (c1037 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1141 : Cut (flags t) 67108928 17180008976 := propagate (add 19 (c1138 h st hn) (add 10 (c1134 h st hn) (add 5 (c868 h st hn) (add 25 (c1016 h st) (add 27 (c967 h st) (add 20 (c227 h) (add 33 (c1046 h st) (add 11 (c1139 h st) (add 12 (c876 h st hn) (add 18 (c949 h st hn) (add 2 (c76 h st) (add 0 (c1140 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1142 : Cut (flags t) 67108928 17180008464 := propagate (add 5 (c868 h st hn) (add 10 (c1134 h st hn) (add 11 (c1139 h st) (add 19 (c1138 h st hn) (add 12 (c876 h st hn) (add 18 (c949 h st hn) (add 25 (c1016 h st) (add 27 (c967 h st) (add 20 (c227 h) (add 9 (c1141 h st hn) (add 2 (c266 h) (add 1 (c265 h) (add 0 (c144 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1143 : Cut (flags t) 64 17180008464 := propagate (add 10 (c1134 h st hn) (add 5 (c868 h st hn) (add 19 (c1138 h st hn) (add 26 (c1142 h st hn) (add 25 (c966 h st) (add 33 (c974 h st hn) (add 0 (c1044 h st) (nil (flags t))))))))) (by decide +kernel)
include h st in
private theorem c1144 : Cut (flags t) 17179869184 67240960 := propagate (add 25 (c966 h st) (add 27 (c968 h st) (add 0 (c49 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1145 : Cut (flags t) 17381988416 8624678452 := propagate (add 1 (c1113 h st hn) (add 0 (c112 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1146 : Cut (flags t) 64 139280 := propagate (add 18 (c949 h st hn) (add 5 (c868 h st hn) (add 10 (c1134 h st hn) (add 34 (c1143 h st hn) (add 26 (c1144 h st) (add 25 (c1016 h st) (add 33 (c1046 h st) (add 12 (c767 h st) (add 27 (c967 h st) (add 11 (c547 h) (add 20 (c560 h) (add 19 (c227 h) (add 9 (c188 h) (add 2 (c76 h st) (add 0 (c1145 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1147 : Cut (flags t) 17381595200 8625071668 := propagate (add 1 (c1112 h st hn) (add 0 (c1111 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1148 : Cut (flags t) 17381595200 8625071156 := propagate (add 9 (c1147 h st hn) (add 1 (c540 h) (add 0 (c144 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1149 : Cut (flags t) 17247377984 8759288884 := propagate (add 1 (c1095 h st hn) (add 0 (c144 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1150 : Cut (flags t) 17247377472 8759289396 := propagate (add 1 (c1093 h st hn) (add 0 (c1094 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1151 : Cut (flags t) 17247377472 8759288884 := propagate (add 9 (c1149 h st hn) (add 0 (c1150 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1152 : Cut (flags t) 17247377472 8625071156 := propagate (add 27 (c1148 h st hn) (add 0 (c1151 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1153 : Cut (flags t) 17246978112 9232 := propagate (add 18 (c949 h st hn) (add 17 (c1146 h st hn) (add 20 (c520 h) (add 25 (c47 h) (add 2 (c6 h) (add 5 (c868 h st hn) (add 19 (c257 h) (add 33 (c1046 h st) (add 11 (c982 h st) (add 12 (c876 h st hn) (add 0 (c1152 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1154 : Cut (flags t) 17179871232 67634208 := propagate (add 12 (c876 h st hn) (add 33 (c974 h st hn) (add 0 (c564 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1155 : Cut (flags t) 17179869248 9232 := propagate (add 18 (c949 h st hn) (add 17 (c1146 h st hn) (add 25 (c47 h) (add 2 (c6 h) (add 5 (c868 h st hn) (add 20 (c520 h) (add 26 (c1153 h st hn) (add 27 (c969 h st) (add 11 (c547 h) (add 19 (c1154 h st hn) (add 33 (c291 h) (add 12 (c973 h st hn) (add 9 (c188 h) (add 1 (c112 h) (add 0 (c1110 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1156 : Cut (flags t) 524352 67118096 := propagate (add 17 (c1146 h st hn) (add 18 (c949 h st hn) (add 25 (c47 h) (add 27 (c969 h st) (add 20 (c428 h) (add 34 (c1155 h st hn) (add 2 (c6 h) (add 5 (c868 h st hn) (add 33 (c291 h) (add 12 (c973 h st hn) (add 11 (c15 h) (add 9 (c188 h) (add 1 (c112 h) (add 0 (c1022 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1157 : Cut (flags t) 8724550208 17282116660 := propagate (add 1 (c1065 h st hn) (add 0 (c144 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1158 : Cut (flags t) 64 67118096 := propagate (add 34 (c1155 h st hn) (add 18 (c949 h st hn) (add 17 (c1146 h st hn) (add 25 (c47 h) (add 2 (c6 h) (add 5 (c868 h st hn) (add 27 (c969 h st) (add 20 (c428 h) (add 19 (c1156 h st hn) (add 12 (c876 h st hn) (add 33 (c974 h st hn) (add 11 (c1067 h st hn) (add 9 (c367 h) (add 0 (c1157 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1159 : Cut (flags t) 201726016 25804940852 := propagate (add 1 (c1029 h st hn) (add 0 (c1030 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1160 : Cut (flags t) 134217792 9232 := propagate (add 5 (c868 h st hn) (add 17 (c1146 h st hn) (add 18 (c949 h st hn) (add 26 (c1158 h st hn) (add 19 (c257 h) (add 12 (c876 h st hn) (add 33 (c1046 h st) (add 11 (c982 h st) (add 34 (c1155 h st hn) (add 25 (c47 h) (add 2 (c6 h) (add 20 (c428 h) (add 9 (c231 h) (add 0 (c1159 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1161 : Cut (flags t) 68556864 25938110004 := propagate (add 1 (c1010 h st hn) (add 0 (c1009 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1162 : Cut (flags t) 68556864 25938109492 := propagate (add 9 (c1161 h st hn) (add 1 (c168 h) (add 0 (c144 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1163 : Cut (flags t) 64 9232 := propagate (add 18 (c949 h st hn) (add 17 (c1146 h st hn) (add 25 (c47 h) (add 2 (c6 h) (add 5 (c868 h st hn) (add 34 (c1155 h st hn) (add 26 (c1158 h st hn) (add 19 (c257 h) (add 33 (c1046 h st) (add 11 (c982 h st) (add 12 (c876 h st hn) (add 27 (c1160 h st hn) (add 20 (c978 h st hn) (add 0 (c1162 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c1164 : Cut (flags t) 67503104 48 := propagate (add 11 (c651 h st) (add 33 (c1046 h st) (add 0 (c980 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1165 : Cut (flags t) 394240 8589934640 := propagate (add 26 (c1164 h st) (add 11 (c651 h st) (add 2 (c6 h) (add 12 (c973 h st hn) (add 19 (c974 h st hn) (add 0 (c1089 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c1166 : Cut (flags t) 8590334976 17179877376 := propagate (add 27 (c1041 h st hn) (add 20 (c1067 h st hn) (add 0 (c428 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1167 : Cut (flags t) 8590334976 8192 := propagate (add 34 (c1166 h st hn) (add 0 (c564 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1168 : Cut (flags t) 64 8208 := propagate (add 18 (c949 h st hn) (add 5 (c868 h st hn) (add 17 (c1146 h st hn) (add 10 (c1163 h st hn) (add 11 (c651 h st) (add 33 (c1165 h st hn) (add 19 (c291 h) (add 12 (c711 h st hn) (add 0 (c1167 h st hn) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c1169 : Cut (flags t) 8590330880 8192 := propagate (add 5 (c868 h st hn) (add 19 (c291 h) (add 26 (c44 h) (add 12 (c1167 h st hn) (add 0 (c971 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c1170 : Cut (flags t) 25837177936 131072 := propagate (add 25 (c116 h) (add 27 (c1092 h st) (add 0 (c45 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1171 : Cut (flags t) 8589937728 12288 := propagate (add 18 (c949 h st hn) (add 17 (c1169 h st hn) (add 4 (c1168 h st hn) (add 2 (c502 h) (add 25 (c116 h) (add 5 (c868 h st hn) (add 9 (c77 h st) (add 19 (c41 h) (add 26 (c971 h st hn) (add 34 (c1170 h st) (add 20 (c231 h) (add 27 (c469 h) (add 1 (c327 h) (add 0 (c1054 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1172 : Cut (flags t) 8589937728 8192 := propagate (add 18 (c949 h st hn) (add 4 (c1168 h st hn) (add 2 (c502 h) (add 25 (c116 h) (add 5 (c868 h st hn) (add 17 (c1169 h st hn) (add 12 (c1171 h st hn) (add 19 (c50 h) (add 34 (c564 h) (add 27 (c1041 h st hn) (add 20 (c1067 h st hn) (add 26 (c36 h) (add 1 (c426 h) (add 9 (c144 h) (add 0 (c1084 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1173 : Cut (flags t) 8725468240 17281198628 := propagate (add 1 (c1083 h st hn) (add 0 (c421 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1174 : Cut (flags t) 8725468240 17281198116 := propagate (add 9 (c1173 h st hn) (add 1 (c144 h) (add 0 (c423 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1175 : Cut (flags t) 8724419664 17281198116 := propagate (add 20 (c1174 h st hn) (add 9 (c3 h) (add 1 (c144 h) (add 0 (c1064 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1176 : Cut (flags t) 8724419664 101328932 := propagate (add 34 (c1175 h st hn) (add 20 (c52 h) (add 1 (c508 h) (add 9 (c3 h) (add 0 (c589 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1177 : Cut (flags t) 8657048640 139264 := propagate (add 4 (c1168 h st hn) (add 25 (c116 h) (add 18 (c949 h st hn) (add 27 (c245 h) (add 34 (c1092 h st) (add 0 (c1061 h st hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c1178 : Cut (flags t) 8589939776 139264 := propagate (add 11 (c1172 h st hn) (add 18 (c949 h st hn) (add 4 (c1168 h st hn) (add 2 (c502 h) (add 25 (c116 h) (add 5 (c868 h st hn) (add 26 (c1177 h st hn) (add 27 (c970 h st) (add 19 (c412 h) (add 0 (c1176 h st hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c1179 : Cut (flags t) 8724153408 663552 := propagate (add 12 (c1178 h st hn) (add 5 (c868 h st hn) (add 26 (c971 h st hn) (add 4 (c1168 h st hn) (add 9 (c77 h st) (add 11 (c1172 h st hn) (add 18 (c949 h st hn) (add 2 (c502 h) (add 25 (c116 h) (add 20 (c227 h) (add 34 (c560 h) (add 1 (c467 h) (add 0 (c1088 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1180 : Cut (flags t) 8658355792 17348311076 := propagate (add 1 (c1052 h st hn) (add 0 (c1053 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1181 : Cut (flags t) 8589935680 663552 := propagate (add 4 (c1168 h st hn) (add 12 (c1178 h st hn) (add 9 (c77 h st) (add 11 (c1172 h st hn) (add 18 (c949 h st hn) (add 2 (c502 h) (add 25 (c116 h) (add 5 (c868 h st hn) (add 26 (c971 h st hn) (add 27 (c1179 h st hn) (add 34 (c1092 h st) (add 20 (c978 h st hn) (add 0 (c1180 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1182 : Cut (flags t) 8589935680 139264 := propagate (add 4 (c1168 h st hn) (add 25 (c116 h) (add 18 (c949 h st hn) (add 19 (c1181 h st hn) (add 26 (c311 h) (add 0 (c412 h) (nil (flags t)))))))) (by decide +kernel)
include h in
private theorem c1183 : Cut (flags t) 8590333522 0 := propagate (add 20 (c284 h) (add 27 (c370 h) (add 34 (c563 h) (add 0 (c108 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1184 : Cut (flags t) 8589939776 8192 := propagate (add 18 (c949 h st hn) (add 17 (c1182 h st hn) (add 19 (c291 h) (add 11 (c1172 h st hn) (add 4 (c1168 h st hn) (add 2 (c502 h) (add 5 (c868 h st hn) (add 9 (c986 h st) (add 1 (c144 h) (add 0 (c1183 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c1185 : Cut (flags t) 8589935680 8192 := propagate (add 18 (c949 h st hn) (add 4 (c1168 h st hn) (add 2 (c502 h) (add 5 (c868 h st hn) (add 17 (c1182 h st hn) (add 19 (c291 h) (add 12 (c1184 h st hn) (add 9 (c77 h st) (add 26 (c971 h st hn) (add 1 (c988 h st) (add 34 (c571 h) (add 27 (c458 h) (add 20 (c337 h) (add 0 (c978 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1186 : Cut (flags t) 132160 134225920 := propagate (add 4 (c1168 h st hn) (add 5 (c868 h st hn) (add 18 (c949 h st hn) (add 33 (c1185 h st hn) (add 19 (c160 h) (add 2 (c502 h) (add 26 (c257 h) (add 12 (c973 h st hn) (add 1 (c112 h) (add 9 (c188 h) (add 34 (c1108 h st hn) (add 25 (c116 h) (add 20 (c978 h st hn) (add 11 (c114 h) (add 0 (c989 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1187 : Cut (flags t) 132160 8192 := propagate (add 4 (c1168 h st hn) (add 5 (c868 h st hn) (add 18 (c949 h st hn) (add 33 (c1185 h st hn) (add 19 (c160 h) (add 2 (c502 h) (add 26 (c257 h) (add 12 (c973 h st hn) (add 9 (c188 h) (add 1 (c112 h) (add 27 (c1186 h st hn) (add 20 (c428 h) (add 11 (c198 h) (add 0 (c985 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1188 : Cut (flags t) 135009362 25871655460 := propagate (add 11 (c1020 h st hn) (add 0 (c1021 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1189 : Cut (flags t) 135009362 25870606884 := propagate (add 20 (c1188 h st hn) (add 11 (c208 h) (add 0 (c1024 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1190 : Cut (flags t) 5184 67117056 := propagate (add 4 (c1168 h st hn) (add 5 (c868 h st hn) (add 18 (c949 h st hn) (add 33 (c1185 h st hn) (add 19 (c160 h) (add 2 (c502 h) (add 1 (c112 h) (add 9 (c188 h) (add 17 (c1187 h st hn) (add 34 (c1108 h st hn) (add 25 (c116 h) (add 27 (c970 h st) (add 0 (c1189 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1191 : Cut (flags t) 5184 8192 := propagate (add 5 (c868 h st hn) (add 4 (c1168 h st hn) (add 33 (c1185 h st hn) (add 34 (c1108 h st hn) (add 25 (c116 h) (add 26 (c1190 h st hn) (add 11 (c915 h st hn) (add 0 (c173 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c1192 : Cut (flags t) 1088 8192 := propagate (add 18 (c949 h st hn) (add 4 (c1168 h st hn) (add 2 (c502 h) (add 25 (c116 h) (add 5 (c868 h st hn) (add 33 (c1185 h st hn) (add 34 (c1108 h st hn) (add 19 (c160 h) (add 17 (c1187 h st hn) (add 12 (c1191 h st hn) (add 9 (c77 h st) (add 26 (c973 h st hn) (add 11 (c931 h st hn) (add 20 (c7 h) (add 1 (c125 h) (add 27 (c978 h st hn) (add 0 (c1034 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1193 : Cut (flags t) 64 8589946880 := propagate (add 4 (c1168 h st hn) (add 5 (c868 h st hn) (add 18 (c949 h st hn) (add 19 (c160 h) (add 10 (c1192 h st hn) (add 25 (c116 h) (add 26 (c973 h st hn) (add 17 (c767 h st) (add 0 (c257 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c1194 : Cut (flags t) 64 8589942784 := propagate (add 10 (c1192 h st hn) (add 18 (c949 h st hn) (add 4 (c1168 h st hn) (add 2 (c502 h) (add 25 (c116 h) (add 5 (c868 h st hn) (add 34 (c1108 h st hn) (add 19 (c160 h) (add 12 (c1193 h st hn) (add 9 (c188 h) (add 1 (c112 h) (add 11 (c96 h st) (add 17 (c1036 h st) (add 26 (c257 h) (add 27 (c969 h st) (add 20 (c428 h) (add 0 (c1023 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1195 : Cut (flags t) 4160 67117056 := propagate (add 33 (c1194 h st hn) (add 10 (c1192 h st hn) (add 18 (c949 h st hn) (add 4 (c1168 h st hn) (add 2 (c502 h) (add 25 (c116 h) (add 5 (c868 h st hn) (add 17 (c966 h st) (add 27 (c969 h st) (add 11 (c371 h) (add 19 (c291 h) (add 20 (c428 h) (add 34 (c547 h) (add 9 (c367 h) (add 1 (c144 h) (add 0 (c1066 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h in
private theorem c1196 : Cut (flags t) 8657441360 17179869216 := propagate (add 2 (c502 h) (add 1 (c144 h) (add 20 (c340 h) (add 27 (c459 h) (add 0 (c108 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1197 : Cut (flags t) 135232 17179877376 := propagate (add 26 (c1195 h st hn) (add 33 (c1194 h st hn) (add 10 (c1192 h st hn) (add 4 (c1168 h st hn) (add 18 (c949 h st hn) (add 5 (c868 h st hn) (add 9 (c1196 h) (add 11 (c96 h st) (add 20 (c1067 h st hn) (add 27 (c1059 h st hn) (add 0 (c428 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1198 : Cut (flags t) 135232 8192 := propagate (add 26 (c1195 h st hn) (add 33 (c1194 h st hn) (add 10 (c1192 h st hn) (add 4 (c1168 h st hn) (add 18 (c949 h st hn) (add 34 (c1197 h st hn) (add 11 (c564 h) (add 1 (c508 h) (add 9 (c367 h) (add 0 (c573 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c1199 : Cut (flags t) 4160 8192 := propagate (add 33 (c1194 h st hn) (add 10 (c1192 h st hn) (add 18 (c949 h st hn) (add 4 (c1168 h st hn) (add 2 (c502 h) (add 25 (c116 h) (add 5 (c868 h st hn) (add 26 (c1195 h st hn) (add 19 (c311 h) (add 17 (c1198 h st hn) (add 27 (c967 h st) (add 20 (c227 h) (add 11 (c471 h) (add 9 (c96 h st) (add 1 (c144 h) (add 0 (c470 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1200 : Cut (flags t) 64 8192 := propagate (add 5 (c868 h st hn) (add 18 (c949 h st hn) (add 4 (c1168 h st hn) (add 25 (c116 h) (add 10 (c1192 h st hn) (add 33 (c1194 h st hn) (add 12 (c1199 h st hn) (add 19 (c876 h st hn) (add 17 (c767 h st) (add 0 (c291 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c1201 : Cut (flags t) 1572864 96 := propagate (add 2 (c174 h) (add 9 (c7 h) (add 0 (c76 h st) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c1202 : Cut (flags t) 524288 12384 := propagate (add 20 (c64 h st) (add 0 (c1201 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1203 : Cut (flags t) 0 12384 := propagate (add 19 (c1202 h st) (add 10 (c876 h st hn) (add 33 (c972 h st hn) (add 26 (c971 h st hn) (add 25 (c650 h st) (add 4 (c711 h st hn) (add 27 (c1031 h st) (add 20 (c67 h st) (add 2 (c78 h st) (add 9 (c77 h st) (add 34 (c976 h st hn) (add 1 (c578 h) (add 18 (c652 h) (add 17 (c929 h st hn) (add 11 (c357 h) (add 0 (c583 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1204 : Cut (flags t) 0 8288 := propagate (add 12 (c62 h st) (add 0 (c1203 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1205 : Cut (flags t) 0 8192 := propagate (add 5 (c868 h st hn) (add 6 (c1200 h st hn) (add 0 (c1204 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1206 : Cut (flags t) 4096 0 := propagate (add 13 (c1205 h st hn) (add 0 (c101 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1207 : Cut (flags t) 8658226194 168559204 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 34 (c1050 h st hn) (add 0 (c565 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1208 : Cut (flags t) 8658224146 168559204 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 11 (c1207 h st hn) (add 34 (c317 h) (add 0 (c1120 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1209 : Cut (flags t) 8658224146 168297060 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 18 (c1208 h st hn) (add 34 (c652 h) (add 11 (c44 h) (add 0 (c1060 h st hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c1210 : Cut (flags t) 8658355218 17348297316 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 11 (c1056 h st hn) (add 0 (c1055 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1211 : Cut (flags t) 8658093074 168297060 := propagate (add 12 (c1206 h st hn) (add 17 (c1209 h st hn) (add 18 (c929 h st hn) (add 34 (c652 h) (add 0 (c1210 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1212 : Cut (flags t) 1048576 524352 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 5 (c60 h st) (add 33 (c972 h st hn) (add 4 (c711 h st hn) (add 26 (c971 h st hn) (add 10 (c876 h st hn) (add 27 (c256 h) (add 25 (c650 h st) (add 9 (c147 h) (add 2 (c76 h st) (add 1 (c318 h) (add 0 (c1211 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1213 : Cut (flags t) 25837306896 169347684 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 1 (c1117 h st hn) (add 0 (c421 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1214 : Cut (flags t) 0 524864 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 5 (c60 h st) (add 33 (c972 h st hn) (add 4 (c711 h st hn) (add 26 (c971 h st hn) (add 10 (c876 h st hn) (add 27 (c256 h) (add 20 (c1212 h st hn) (add 34 (c977 h st hn) (add 18 (c587 h) (add 2 (c502 h) (add 11 (c565 h) (add 25 (c650 h st) (add 17 (c3 h) (add 0 (c1213 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1215 : Cut (flags t) 0 524352 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 5 (c60 h st) (add 10 (c876 h st hn) (add 33 (c972 h st hn) (add 26 (c971 h st hn) (add 25 (c650 h st) (add 27 (c256 h) (add 4 (c711 h st hn) (add 20 (c1212 h st hn) (add 34 (c977 h st hn) (add 18 (c587 h) (add 11 (c565 h) (add 2 (c502 h) (add 9 (c1214 h st hn) (add 1 (c569 h) (add 17 (c575 h) (add 0 (c1116 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1216 : Cut (flags t) 8657044992 68 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 1 (c569 h) (add 11 (c123 h) (add 4 (c651 h st) (add 25 (c650 h st) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 27 (c1031 h st) (add 18 (c311 h) (add 17 (c40 h) (add 34 (c977 h st hn) (add 0 (c1118 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c1217 : Cut (flags t) 8590591488 2048 := propagate (add 25 (c650 h st) (add 18 (c291 h) (add 0 (c357 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1218 : Cut (flags t) 8589936128 68 := propagate (add 13 (c1205 h st hn) (add 1 (c569 h) (add 11 (c123 h) (add 25 (c650 h st) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 26 (c1216 h st hn) (add 17 (c1217 h st) (add 18 (c412 h) (add 27 (c970 h st) (add 34 (c593 h) (add 0 (c275 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1219 : Cut (flags t) 1536 68 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 1 (c569 h) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 25 (c650 h st) (add 11 (c123 h) (add 4 (c651 h st) (add 33 (c1218 h st hn) (add 26 (c973 h st hn) (add 18 (c493 h) (add 27 (c1031 h st) (add 17 (c257 h) (add 34 (c977 h st hn) (add 0 (c1103 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1220 : Cut (flags t) 512 8589934660 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 10 (c1219 h st hn) (add 18 (c815 h st hn) (add 1 (c569 h) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 26 (c973 h st hn) (add 11 (c493 h) (add 27 (c1031 h st) (add 4 (c236 h) (add 34 (c977 h st hn) (add 25 (c1016 h st) (add 0 (c486 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1221 : Cut (flags t) 67109376 68 := propagate (add 13 (c1205 h st hn) (add 33 (c1220 h st hn) (add 10 (c1219 h st hn) (add 19 (c1215 h st hn) (add 5 (c60 h st) (add 27 (c1031 h st) (add 17 (c310 h) (add 0 (c182 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c1222 : Cut (flags t) 8724810242 17281844324 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 4 (c1080 h st hn) (add 0 (c1078 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1223 : Cut (flags t) 2560 33554500 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 10 (c1219 h st hn) (add 26 (c1221 h st hn) (add 27 (c969 h st) (add 17 (c966 h st) (add 33 (c1220 h st hn) (add 18 (c815 h st hn) (add 1 (c569 h) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 34 (c565 h) (add 0 (c1222 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1224 : Cut (flags t) 512 33554500 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 26 (c1221 h st hn) (add 33 (c1220 h st hn) (add 10 (c1219 h st hn) (add 18 (c815 h st hn) (add 1 (c569 h) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 17 (c966 h st) (add 27 (c969 h st) (add 11 (c1223 h st hn) (add 4 (c979 h st) (add 34 (c275 h) (add 0 (c1123 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1225 : Cut (flags t) 512 68 := propagate (add 5 (c60 h st) (add 33 (c1220 h st hn) (add 25 (c1224 h st hn) (add 4 (c116 h) (add 0 (c1044 h st) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c1226 : Cut (flags t) 8623489024 32 := propagate (add 4 (c116 h) (add 0 (c1044 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1227 : Cut (flags t) 8589935104 1104 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 5 (c60 h st) (add 26 (c1046 h st) (add 25 (c1226 h st) (add 2 (c1225 h st hn) (add 1 (c349 h) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 17 (c966 h st) (add 27 (c969 h st) (add 18 (c6 h) (add 11 (c979 h st) (add 34 (c565 h) (add 0 (c1079 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1228 : Cut (flags t) 8589935104 80 := propagate (add 13 (c1205 h st hn) (add 2 (c1225 h st hn) (add 1 (c349 h) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 10 (c1227 h st hn) (add 27 (c1069 h st) (add 11 (c651 h st) (add 34 (c977 h st hn) (add 0 (c565 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1229 : Cut (flags t) 25770329620 169216098 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 26 (c1119 h st hn) (add 0 (c970 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1230 : Cut (flags t) 8589936128 64 := propagate (add 13 (c1205 h st hn) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 2 (c1225 h st hn) (add 4 (c1228 h st hn) (add 34 (c405 h) (add 11 (c565 h) (add 18 (c502 h) (add 25 (c1226 h st) (add 1 (c349 h) (add 27 (c1069 h st) (add 17 (c357 h) (add 0 (c1229 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1231 : Cut (flags t) 25770459668 101977186 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 27 (c1124 h st hn) (add 0 (c969 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1232 : Cut (flags t) 8589935104 64 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 2 (c1225 h st hn) (add 1 (c349 h) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 25 (c1226 h st) (add 4 (c1228 h st hn) (add 34 (c405 h) (add 18 (c502 h) (add 11 (c565 h) (add 10 (c1230 h st hn) (add 17 (c791 h st) (add 26 (c336 h) (add 0 (c1231 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1233 : Cut (flags t) 17247504916 8759148642 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 10 (c1096 h st hn) (add 0 (c182 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1234 : Cut (flags t) 528 64 := propagate (add 12 (c1206 h st hn) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 33 (c1232 h st hn) (add 26 (c973 h st hn) (add 27 (c1031 h st) (add 34 (c977 h st hn) (add 2 (c1225 h st hn) (add 1 (c349 h) (add 25 (c116 h) (add 18 (c502 h) (add 17 (c130 h) (add 11 (c493 h) (add 0 (c1233 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1235 : Cut (flags t) 17247504900 8757706768 := propagate (add 13 (c1205 h st hn) (add 10 (c486 h) (add 17 (c40 h) (add 18 (c507 h) (add 0 (c981 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1236 : Cut (flags t) 17247502852 8757706768 := propagate (add 13 (c1205 h st hn) (add 11 (c1235 h st hn) (add 10 (c651 h st) (add 18 (c493 h) (add 17 (c182 h) (add 0 (c6 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c1237 : Cut (flags t) 512 64 := propagate (add 12 (c1206 h st hn) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 2 (c1225 h st hn) (add 33 (c1232 h st hn) (add 26 (c973 h st hn) (add 27 (c1031 h st) (add 34 (c977 h st hn) (add 4 (c1234 h st hn) (add 25 (c1016 h st) (add 0 (c1236 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1238 : Cut (flags t) 0 8623491092 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 10 (c651 h st) (add 18 (c14 h) (add 0 (c815 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1239 : Cut (flags t) 0 8589934672 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 26 (c973 h st hn) (add 27 (c1031 h st) (add 34 (c977 h st hn) (add 9 (c1237 h st hn) (add 2 (c76 h st) (add 1 (c965 h st) (add 25 (c1016 h st) (add 11 (c1238 h st hn) (add 18 (c479 h) (add 10 (c486 h) (add 17 (c1165 h st hn) (add 0 (c1104 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1240 : Cut (flags t) 2048 8589934656 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 4 (c1239 h st hn) (add 25 (c116 h) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 26 (c973 h st hn) (add 27 (c1031 h st) (add 34 (c977 h st hn) (add 9 (c1237 h st hn) (add 2 (c76 h st) (add 1 (c236 h) (add 18 (c479 h) (add 10 (c486 h) (add 17 (c257 h) (add 0 (c1105 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1241 : Cut (flags t) 262144 8589934656 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 11 (c1240 h st hn) (add 4 (c1239 h st hn) (add 25 (c116 h) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 26 (c973 h st hn) (add 27 (c1031 h st) (add 34 (c977 h st hn) (add 9 (c1237 h st hn) (add 2 (c76 h st) (add 10 (c815 h st hn) (add 17 (c257 h) (add 1 (c421 h) (add 0 (c1102 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1242 : Cut (flags t) 0 8589934656 := propagate (add 12 (c1206 h st hn) (add 9 (c1237 h st hn) (add 2 (c76 h st) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 26 (c973 h st hn) (add 4 (c1239 h st hn) (add 25 (c116 h) (add 18 (c1241 h st hn) (add 17 (c2 h) (add 0 (c130 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1243 : Cut (flags t) 67108864 64 := propagate (add 33 (c1242 h st hn) (add 9 (c1237 h st hn) (add 2 (c76 h st) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 18 (c311 h) (add 17 (c310 h) (add 0 (c2 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c1244 : Cut (flags t) 25770460176 236194404 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 1 (c1114 h st hn) (add 0 (c1115 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1245 : Cut (flags t) 25770460176 101976676 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 27 (c1244 h st hn) (add 1 (c1069 h st) (add 0 (c1125 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1246 : Cut (flags t) 8590590992 101976676 := propagate (add 13 (c1205 h st hn) (add 34 (c1245 h st hn) (add 27 (c977 h st hn) (add 0 (c195 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1247 : Cut (flags t) 8724807696 17281846884 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 1 (c1071 h st hn) (add 0 (c1070 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1248 : Cut (flags t) 25904676880 101977700 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 1 (c1122 h st hn) (add 0 (c1121 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1249 : Cut (flags t) 8724807696 101977700 := propagate (add 34 (c1247 h st hn) (add 0 (c1248 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1250 : Cut (flags t) 8590589968 101976676 := propagate (add 10 (c1246 h st hn) (add 27 (c969 h st) (add 0 (c1249 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1251 : Cut (flags t) 16 263232 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 33 (c1242 h st hn) (add 25 (c1226 h st) (add 26 (c1243 h st hn) (add 9 (c1237 h st hn) (add 2 (c76 h st) (add 17 (c2 h) (add 11 (c1250 h st hn) (add 34 (c565 h) (add 27 (c977 h st hn) (add 1 (c1004 h st) (add 0 (c1073 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1252 : Cut (flags t) 8724810768 17281843812 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 1 (c1081 h st hn) (add 0 (c1069 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1253 : Cut (flags t) 8590589968 101974628 := propagate (add 13 (c1205 h st hn) (add 11 (c1250 h st hn) (add 34 (c565 h) (add 27 (c977 h st hn) (add 10 (c1251 h st hn) (add 0 (c1252 h st hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c1254 : Cut (flags t) 16 262208 := propagate (add 26 (c1243 h st hn) (add 5 (c60 h st) (add 33 (c1242 h st hn) (add 25 (c1226 h st) (add 9 (c1237 h st hn) (add 2 (c76 h st) (add 19 (c1215 h st hn) (add 20 (c1201 h st) (add 17 (c2 h) (add 0 (c1253 h st hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c1255 : Cut (flags t) 262144 64 := propagate (add 26 (c1243 h st hn) (add 5 (c60 h st) (add 33 (c1242 h st hn) (add 25 (c1226 h st) (add 19 (c1215 h st hn) (add 17 (c291 h) (add 0 (c412 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c1256 : Cut (flags t) 524288 96 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 20 (c1201 h st) (add 9 (c1237 h st hn) (add 2 (c76 h st) (add 33 (c1242 h st hn) (add 25 (c1226 h st) (add 26 (c1243 h st hn) (add 18 (c1255 h st hn) (add 17 (c2 h) (add 4 (c1254 h st hn) (add 10 (c866 h st) (add 11 (c979 h st) (add 1 (c965 h st) (add 27 (c969 h st) (add 34 (c565 h) (add 0 (c1072 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1257 : Cut (flags t) 0 64 := propagate (add 5 (c60 h st) (add 19 (c1215 h st hn) (add 0 (c1256 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1258 : Cut (flags t) 8724809728 17281844788 := propagate (add 6 (c1257 h st hn) (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 1 (c1074 h st hn) (add 0 (c999 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1259 : Cut (flags t) 8724809760 17281844756 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 1 (c1077 h st hn) (add 0 (c1076 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1260 : Cut (flags t) 8724809728 17281844756 := propagate (add 5 (c1258 h st hn) (add 0 (c1259 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1261 : Cut (flags t) 8590589952 100925968 := propagate (add 13 (c1205 h st hn) (add 10 (c866 h st) (add 27 (c969 h st) (add 20 (c719 h) (add 11 (c979 h st) (add 34 (c565 h) (add 2 (c76 h st) (add 0 (c1260 h st hn) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c1262 : Cut (flags t) 8724810240 0 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 1 (c406 h) (add 2 (c407 h) (add 5 (c408 h) (add 0 (c125 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c1263 : Cut (flags t) 8590589952 100925456 := propagate (add 10 (c866 h st) (add 11 (c979 h st) (add 27 (c969 h st) (add 9 (c1261 h st hn) (add 0 (c1262 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1264 : Cut (flags t) 8590589952 67371024 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 10 (c866 h st) (add 11 (c979 h st) (add 34 (c565 h) (add 25 (c1263 h st hn) (add 5 (c1044 h st) (add 27 (c445 h) (add 1 (c1011 h st) (add 20 (c117 h) (add 9 (c7 h) (add 2 (c31 h) (add 0 (c1045 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1265 : Cut (flags t) 8590592000 67372544 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 4 (c1264 h st hn) (add 1 (c104 h) (add 34 (c565 h) (add 2 (c76 h st) (add 25 (c116 h) (add 27 (c969 h st) (add 5 (c79 h st) (add 20 (c719 h) (add 0 (c1075 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1266 : Cut (flags t) 8724809728 67371520 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 10 (c1265 h st hn) (add 4 (c1264 h st hn) (add 1 (c104 h) (add 34 (c565 h) (add 2 (c76 h st) (add 25 (c116 h) (add 20 (c719 h) (add 5 (c411 h) (add 0 (c1082 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1267 : Cut (flags t) 8590593040 17415012902 := propagate (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 12 (c1206 h st hn) (add 20 (c1043 h st hn) (add 0 (c1039 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1268 : Cut (flags t) 8590592000 67371520 := propagate (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 2 (c76 h st) (add 4 (c1264 h st hn) (add 25 (c116 h) (add 34 (c565 h) (add 1 (c104 h) (add 10 (c1265 h st hn) (add 27 (c1266 h st hn) (add 5 (c1040 h st) (add 0 (c1267 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1269 : Cut (flags t) 8590589952 67371520 := propagate (add 12 (c1206 h st hn) (add 6 (c1257 h st hn) (add 4 (c1264 h st hn) (add 2 (c76 h st) (add 11 (c1268 h st hn) (add 5 (c83 h st) (add 10 (c85 h st) (add 0 (c94 h st) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c1270 : Cut (flags t) 131600 264192 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 6 (c1257 h st hn) (add 20 (c147 h) (add 25 (c116 h) (add 34 (c275 h) (add 10 (c357 h) (add 2 (c485 h) (add 0 (c86 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c1271 : Cut (flags t) 8590589952 67371008 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 4 (c1264 h st hn) (add 25 (c116 h) (add 9 (c1269 h st hn) (add 11 (c1270 h st hn) (add 1 (c104 h) (add 27 (c1262 h st hn) (add 10 (c969 h st) (add 2 (c988 h st) (add 0 (c278 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1272 : Cut (flags t) 8724678144 393216 := propagate (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 1 (c38 h) (add 20 (c147 h) (add 34 (c593 h) (add 11 (c275 h) (add 2 (c384 h) (add 5 (c385 h) (add 0 (c125 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c1273 : Cut (flags t) 8725728272 17280926214 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 5 (c1087 h st hn) (add 0 (c437 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1274 : Cut (flags t) 8590458896 67371008 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 17 (c1271 h st hn) (add 25 (c116 h) (add 10 (c966 h st) (add 27 (c970 h st) (add 1 (c38 h) (add 9 (c1272 h st hn) (add 2 (c76 h st) (add 20 (c2 h) (add 34 (c562 h) (add 11 (c317 h) (add 0 (c1273 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1275 : Cut (flags t) 8725728256 17280926230 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 5 (c1086 h st hn) (add 0 (c437 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1276 : Cut (flags t) 8590461952 67371520 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 34 (c565 h) (add 2 (c76 h st) (add 17 (c1271 h st hn) (add 20 (c2 h) (add 4 (c1274 h st hn) (add 25 (c650 h st) (add 27 (c970 h st) (add 1 (c38 h) (add 0 (c1275 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1277 : Cut (flags t) 8590460928 67371520 := propagate (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 2 (c76 h st) (add 17 (c1271 h st hn) (add 20 (c2 h) (add 4 (c1274 h st hn) (add 10 (c1276 h st hn) (add 27 (c968 h st) (add 25 (c966 h st) (add 5 (c1137 h st hn) (add 0 (c451 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1278 : Cut (flags t) 8589934592 133136 := propagate (add 12 (c1206 h st hn) (add 10 (c651 h st) (add 0 (c791 h st) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c1279 : Cut (flags t) 0 68551680 := propagate (add 27 (c968 h st) (add 25 (c966 h st) (add 0 (c209 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1280 : Cut (flags t) 8590458880 67371008 := propagate (add 13 (c1205 h st hn) (add 17 (c1271 h st hn) (add 4 (c1274 h st hn) (add 11 (c1278 h st hn) (add 9 (c1277 h st hn) (add 20 (c147 h) (add 10 (c1279 h st) (add 25 (c650 h st) (add 27 (c1272 h st hn) (add 0 (c970 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c1281 : Cut (flags t) 134218752 67895296 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 9 (c1063 h st hn) (add 20 (c1085 h st hn) (add 0 (c743 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1282 : Cut (flags t) 8589934592 67371008 := propagate (add 6 (c1257 h st hn) (add 12 (c1206 h st hn) (add 19 (c1280 h st hn) (add 10 (c761 h st hn) (add 5 (c971 h st hn) (add 25 (c650 h st) (add 27 (c1281 h st hn) (add 4 (c1040 h st) (add 17 (c970 h st) (add 0 (c866 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c1283 : Cut (flags t) 8591379488 17415275028 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 1 (c1042 h st hn) (add 0 (c288 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1284 : Cut (flags t) 8590065664 67633152 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 5 (c971 h st hn) (add 18 (c1282 h st hn) (add 2 (c6 h) (add 25 (c47 h) (add 10 (c815 h st hn) (add 11 (c829 h st) (add 27 (c1068 h st hn) (add 9 (c35 h) (add 34 (c565 h) (add 4 (c1040 h st) (add 20 (c108 h) (add 0 (c1283 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1285 : Cut (flags t) 1024 67764224 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 25 (c650 h st) (add 27 (c970 h st) (add 9 (c1063 h st hn) (add 20 (c1085 h st hn) (add 2 (c76 h st) (add 0 (c3 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c1286 : Cut (flags t) 8589934592 67633152 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 18 (c1282 h st hn) (add 5 (c971 h st hn) (add 17 (c1284 h st hn) (add 10 (c1285 h st hn) (add 2 (c815 h st hn) (add 11 (c791 h st) (add 27 (c968 h st) (add 25 (c966 h st) (add 9 (c76 h st) (add 0 (c444 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1287 : Cut (flags t) 8590721024 67239936 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 25 (c412 h) (add 4 (c116 h) (add 10 (c650 h st) (add 11 (c180 h) (add 5 (c1044 h st) (add 27 (c968 h st) (add 0 (c446 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c1288 : Cut (flags t) 8589934592 67108864 := propagate (add 18 (c1282 h st hn) (add 19 (c1286 h st hn) (add 17 (c291 h) (add 0 (c1287 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1289 : Cut (flags t) 8590458912 1024 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 26 (c1288 h st hn) (add 17 (c310 h) (add 25 (c48 h) (add 27 (c967 h st) (add 11 (c791 h st) (add 18 (c311 h) (add 9 (c465 h) (add 20 (c54 h) (add 2 (c76 h st) (add 0 (c2 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c1290 : Cut (flags t) 0 1442304 := propagate (add 2 (c76 h st) (add 0 (c2 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1291 : Cut (flags t) 8590458880 1024 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 26 (c1288 h st hn) (add 17 (c310 h) (add 18 (c311 h) (add 25 (c48 h) (add 11 (c791 h st) (add 27 (c967 h st) (add 5 (c1289 h st hn) (add 4 (c1046 h st) (add 1 (c104 h) (add 20 (c474 h) (add 9 (c1290 h st) (add 2 (c464 h) (add 0 (c125 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1292 : Cut (flags t) 8590461440 0 := propagate (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 10 (c1291 h st hn) (add 26 (c1288 h st hn) (add 1 (c123 h) (add 5 (c309 h) (add 2 (c125 h) (add 4 (c1046 h st) (add 0 (c308 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c1293 : Cut (flags t) 8590460928 0 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 26 (c1288 h st hn) (add 10 (c1291 h st hn) (add 27 (c256 h) (add 17 (c310 h) (add 18 (c311 h) (add 25 (c48 h) (add 34 (c565 h) (add 9 (c1292 h st hn) (add 2 (c76 h st) (add 20 (c1290 h st) (add 5 (c347 h) (add 4 (c1046 h st) (add 1 (c104 h) (add 0 (c1062 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1294 : Cut (flags t) 1024 2592 := propagate (add 12 (c1206 h st hn) (add 6 (c1257 h st hn) (add 4 (c651 h st) (add 2 (c76 h st) (add 0 (c94 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1295 : Cut (flags t) 8657567744 0 := propagate (add 6 (c1257 h st hn) (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 18 (c311 h) (add 10 (c1291 h st hn) (add 11 (c1293 h st hn) (add 4 (c651 h st) (add 5 (c302 h) (add 9 (c1294 h st hn) (add 20 (c147 h) (add 34 (c275 h) (add 2 (c95 h st) (add 0 (c485 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1296 : Cut (flags t) 8589934592 2048 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 26 (c1288 h st hn) (add 19 (c1295 h st hn) (add 25 (c48 h) (add 10 (c336 h) (add 27 (c256 h) (add 4 (c651 h st) (add 5 (c302 h) (add 9 (c1294 h st hn) (add 20 (c147 h) (add 1 (c1048 h st hn) (add 2 (c95 h st) (add 17 (c988 h st) (add 18 (c929 h st hn) (add 34 (c1092 h st) (add 0 (c1047 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1297 : Cut (flags t) 8589935120 4 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 20 (c147 h) (add 11 (c1296 h st hn) (add 34 (c565 h) (add 26 (c1288 h st hn) (add 19 (c1295 h st hn) (add 25 (c48 h) (add 1 (c104 h) (add 5 (c302 h) (add 10 (c876 h st hn) (add 27 (c256 h) (add 17 (c988 h st) (add 18 (c929 h st hn) (add 0 (c1049 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1298 : Cut (flags t) 8589936128 4 := propagate (add 13 (c1205 h st hn) (add 4 (c1297 h st hn) (add 11 (c1296 h st hn) (add 26 (c1288 h st hn) (add 19 (c1295 h st hn) (add 1 (c123 h) (add 17 (c988 h st) (add 18 (c122 h) (add 0 (c297 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c1299 : Cut (flags t) 8589935104 4 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 26 (c1288 h st hn) (add 19 (c1295 h st hn) (add 10 (c1298 h st hn) (add 18 (c815 h st hn) (add 0 (c761 h st hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c1300 : Cut (flags t) 8589935104 1024 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 2 (c1299 h st hn) (add 20 (c147 h) (add 26 (c1288 h st hn) (add 19 (c1295 h st hn) (add 25 (c48 h) (add 18 (c761 h st hn) (add 17 (c6 h) (add 27 (c227 h) (add 0 (c967 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1301 : Cut (flags t) 8657309188 0 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 5 (c307 h) (add 4 (c502 h) (add 0 (c1046 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1302 : Cut (flags t) 8589935104 0 := propagate (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 11 (c1296 h st hn) (add 26 (c1288 h st hn) (add 19 (c1295 h st hn) (add 2 (c1299 h st hn) (add 10 (c1300 h st hn) (add 18 (c1301 h st hn) (add 17 (c297 h) (add 4 (c303 h) (add 0 (c866 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1303 : Cut (flags t) 8589935616 262144 := propagate (add 12 (c1206 h st hn) (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 26 (c1288 h st hn) (add 27 (c256 h) (add 9 (c1302 h st hn) (add 2 (c76 h st) (add 11 (c1296 h st hn) (add 34 (c565 h) (add 19 (c1295 h st hn) (add 25 (c48 h) (add 17 (c297 h) (add 20 (c743 h st) (add 4 (c866 h st) (add 1 (c104 h) (add 5 (c302 h) (add 0 (c1051 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1304 : Cut (flags t) 8589935632 0 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 9 (c1302 h st hn) (add 2 (c76 h st) (add 26 (c1288 h st hn) (add 19 (c1295 h st hn) (add 11 (c1296 h st hn) (add 18 (c1303 h st hn) (add 17 (c44 h) (add 20 (c3 h) (add 27 (c256 h) (add 34 (c565 h) (add 25 (c48 h) (add 1 (c104 h) (add 5 (c302 h) (add 0 (c1057 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1305 : Cut (flags t) 8589935616 0 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 9 (c1302 h st hn) (add 2 (c76 h st) (add 11 (c1296 h st hn) (add 34 (c565 h) (add 26 (c1288 h st hn) (add 19 (c1295 h st hn) (add 25 (c48 h) (add 27 (c256 h) (add 18 (c1303 h st hn) (add 17 (c44 h) (add 20 (c3 h) (add 4 (c1304 h st hn) (add 5 (c711 h st hn) (add 1 (c335 h) (add 0 (c1058 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1306 : Cut (flags t) 8657043456 0 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 19 (c1295 h st hn) (add 9 (c1302 h st hn) (add 2 (c76 h st) (add 10 (c1305 h st hn) (add 18 (c815 h st hn) (add 0 (c761 h st hn) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c1307 : Cut (flags t) 8589934592 0 := propagate (add 26 (c1288 h st hn) (add 0 (c1306 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1308 : Cut (flags t) 2048 168035344 := propagate (add 33 (c1307 h st hn) (add 13 (c1205 h st hn) (add 34 (c16 h) (add 0 (c486 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1309 : Cut (flags t) 67108864 525824 := propagate (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 2 (c76 h st) (add 18 (c815 h st hn) (add 5 (c972 h st hn) (add 20 (c743 h st) (add 17 (c1 h) (add 1 (c1126 h st) (add 4 (c79 h st) (add 27 (c719 h) (add 11 (c979 h st) (add 25 (c1308 h st hn) (add 34 (c526 h) (add 0 (c1017 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1310 : Cut (flags t) 0 132608 := propagate (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 2 (c76 h st) (add 18 (c815 h st hn) (add 20 (c1290 h st) (add 34 (c934 h st) (add 27 (c187 h) (add 0 (c562 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c1311 : Cut (flags t) 67108864 1536 := propagate (add 12 (c1206 h st hn) (add 17 (c1310 h st hn) (add 19 (c1309 h st hn) (add 0 (c129 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1312 : Cut (flags t) 1179648 67372032 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 19 (c975 h st hn) (add 27 (c719 h) (add 25 (c969 h st) (add 11 (c180 h) (add 34 (c1091 h st hn) (add 0 (c109 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c1313 : Cut (flags t) 168429600 17248290324 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 1 (c1026 h st hn) (add 0 (c1025 h st hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c1314 : Cut (flags t) 0 1536 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 33 (c1307 h st hn) (add 2 (c76 h st) (add 18 (c815 h st hn) (add 17 (c1310 h st hn) (add 26 (c1311 h st hn) (add 5 (c973 h st hn) (add 19 (c975 h st hn) (add 4 (c79 h st) (add 20 (c1312 h st hn) (add 11 (c979 h st) (add 34 (c479 h) (add 25 (c16 h) (add 27 (c117 h) (add 0 (c1313 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1315 : Cut (flags t) 131072 67371520 := propagate (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 19 (c975 h st hn) (add 5 (c973 h st hn) (add 10 (c1314 h st hn) (add 25 (c650 h st) (add 2 (c76 h st) (add 4 (c656 h st) (add 11 (c83 h st) (add 34 (c51 h) (add 27 (c1018 h st hn) (add 1 (c104 h) (add 20 (c109 h) (add 0 (c987 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1316 : Cut (flags t) 32 2560 := propagate (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 6 (c1257 h st hn) (add 10 (c1314 h st hn) (add 25 (c650 h st) (add 2 (c76 h st) (add 4 (c1238 h st hn) (add 0 (c83 h st) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c1317 : Cut (flags t) 131072 67109376 := propagate (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 10 (c1314 h st hn) (add 5 (c973 h st hn) (add 19 (c975 h st hn) (add 18 (c1315 h st hn) (add 11 (c1316 h st hn) (add 34 (c1090 h st hn) (add 27 (c1018 h st hn) (add 20 (c108 h) (add 0 (c115 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1318 : Cut (flags t) 67764224 33554432 := propagate (add 33 (c1307 h st hn) (add 18 (c130 h) (add 0 (c257 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1319 : Cut (flags t) 67243008 16 := propagate (add 33 (c1307 h st hn) (add 18 (c866 h st) (add 0 (c980 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1320 : Cut (flags t) 133120 512 := propagate (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 26 (c1317 h st hn) (add 10 (c1314 h st hn) (add 25 (c650 h st) (add 19 (c1318 h st hn) (add 5 (c972 h st hn) (add 2 (c76 h st) (add 4 (c1319 h st hn) (add 0 (c984 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1321 : Cut (flags t) 131072 512 := propagate (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 10 (c1314 h st hn) (add 25 (c650 h st) (add 26 (c1317 h st hn) (add 19 (c1318 h st hn) (add 5 (c972 h st hn) (add 11 (c1320 h st hn) (add 0 (c1316 h st hn) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c1322 : Cut (flags t) 68422704 17348297220 := propagate (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 1 (c1008 h st hn) (add 0 (c104 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c1323 : Cut (flags t) 68422688 17348297236 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 1 (c1007 h st hn) (add 0 (c1006 h st hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c1324 : Cut (flags t) 68422688 17348297220 := propagate (add 4 (c1322 h st hn) (add 0 (c1323 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1325 : Cut (flags t) 67108864 524800 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 10 (c1314 h st hn) (add 27 (c256 h) (add 17 (c1321 h st hn) (add 25 (c650 h st) (add 2 (c76 h st) (add 5 (c972 h st hn) (add 18 (c1 h) (add 20 (c3 h) (add 11 (c1316 h st hn) (add 34 (c652 h) (add 0 (c1324 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1326 : Cut (flags t) 67898400 17348821524 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 1 (c1002 h st hn) (add 0 (c1001 h st hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c1327 : Cut (flags t) 67898400 17348821508 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 4 (c1326 h st hn) (add 1 (c104 h) (add 0 (c1003 h st hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c1328 : Cut (flags t) 67898400 168952324 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 34 (c1327 h st hn) (add 4 (c1092 h st) (add 1 (c39 h) (add 0 (c1107 h st hn) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c1329 : Cut (flags t) 67373088 512 := propagate (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 19 (c1325 h st hn) (add 10 (c1314 h st hn) (add 27 (c256 h) (add 17 (c1321 h st hn) (add 25 (c650 h st) (add 2 (c76 h st) (add 20 (c178 h) (add 0 (c1328 h st hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c1330 : Cut (flags t) 67108864 262656 := propagate (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 33 (c1307 h st hn) (add 10 (c1314 h st hn) (add 27 (c256 h) (add 17 (c1321 h st hn) (add 20 (c1290 h st) (add 34 (c934 h st) (add 0 (c655 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c1331 : Cut (flags t) 68946944 17347772966 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 4 (c1014 h st hn) (add 0 (c1015 h st hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c1332 : Cut (flags t) 68159488 512 := propagate (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 18 (c1330 h st hn) (add 5 (c1329 h st hn) (add 19 (c1325 h st hn) (add 10 (c1314 h st hn) (add 27 (c256 h) (add 17 (c1321 h st hn) (add 25 (c650 h st) (add 2 (c76 h st) (add 34 (c477 h) (add 1 (c176 h) (add 0 (c1331 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1333 : Cut (flags t) 67898368 17348821542 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 4 (c998 h st hn) (add 0 (c1000 h st hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c1334 : Cut (flags t) 67898368 168952358 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 34 (c1333 h st hn) (add 4 (c1092 h st) (add 0 (c1106 h st hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c1335 : Cut (flags t) 67110912 512 := propagate (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 6 (c1257 h st hn) (add 18 (c1330 h st hn) (add 19 (c1325 h st hn) (add 10 (c1314 h st hn) (add 27 (c256 h) (add 17 (c1321 h st hn) (add 25 (c650 h st) (add 2 (c76 h st) (add 5 (c1329 h st hn) (add 20 (c1332 h st hn) (add 1 (c999 h st hn) (add 0 (c1334 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1336 : Cut (flags t) 0 2560 := propagate (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 6 (c1257 h st hn) (add 10 (c1314 h st hn) (add 25 (c650 h st) (add 2 (c76 h st) (add 4 (c1238 h st hn) (add 5 (c1294 h st hn) (add 0 (c83 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c1337 : Cut (flags t) 0 512 := propagate (add 33 (c1307 h st hn) (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 10 (c1314 h st hn) (add 25 (c650 h st) (add 17 (c1321 h st hn) (add 11 (c1336 h st hn) (add 26 (c1335 h st hn) (add 27 (c970 h st) (add 0 (c1018 h st hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c1338 : Cut (flags t) 1048576 0 := propagate (add 9 (c1337 h st hn) (add 13 (c1205 h st hn) (add 0 (c147 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c1339 : Cut (flags t) 3072 67108864 := propagate (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 9 (c1337 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 19 (c975 h st hn) (add 5 (c973 h st hn) (add 25 (c650 h st) (add 1 (c123 h) (add 27 (c1018 h st hn) (add 17 (c970 h st) (add 18 (c35 h) (add 2 (c988 h st) (add 4 (c656 h st) (add 0 (c106 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1340 : Cut (flags t) 131108 17213424640 := propagate (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 4 (c80 h st) (add 18 (c6 h) (add 0 (c16 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1341 : Cut (flags t) 2048 100663296 := propagate (add 9 (c1337 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 20 (c1338 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 10 (c1339 h st hn) (add 19 (c975 h st hn) (add 5 (c973 h st hn) (add 17 (c966 h st) (add 27 (c969 h st) (add 34 (c528 h) (add 2 (c1340 h st hn) (add 18 (c782 h st) (add 4 (c16 h) (add 1 (c104 h) (add 0 (c1019 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1342 : Cut (flags t) 168429600 17247241236 := propagate (add 6 (c1257 h st hn) (add 9 (c1337 h st hn) (add 13 (c1205 h st hn) (add 20 (c1338 h st hn) (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 1 (c1027 h st hn) (add 0 (c214 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c1343 : Cut (flags t) 2048 67108868 := propagate (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 20 (c1338 h st hn) (add 25 (c1341 h st hn) (add 34 (c1091 h st hn) (add 4 (c116 h) (add 10 (c1339 h st hn) (add 19 (c975 h st hn) (add 5 (c973 h st hn) (add 18 (c815 h st hn) (add 17 (c1279 h st) (add 27 (c117 h) (add 0 (c1342 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1344 : Cut (flags t) 133120 67108864 := propagate (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 9 (c1337 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 20 (c1338 h st hn) (add 2 (c1343 h st hn) (add 25 (c1341 h st hn) (add 34 (c1091 h st hn) (add 19 (c975 h st hn) (add 5 (c973 h st hn) (add 27 (c215 h) (add 0 (c117 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1345 : Cut (flags t) 2048 67108864 := propagate (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 20 (c1338 h st hn) (add 9 (c1337 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 19 (c975 h st hn) (add 5 (c973 h st hn) (add 10 (c1339 h st hn) (add 25 (c1341 h st hn) (add 2 (c1343 h st hn) (add 17 (c1344 h st hn) (add 27 (c182 h) (add 18 (c1279 h st) (add 0 (c220 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c1346 : Cut (flags t) 33554432 2048 := propagate (add 10 (c650 h st) (add 0 (c180 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1347 : Cut (flags t) 0 67109888 := propagate (add 9 (c1337 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 11 (c1345 h st hn) (add 25 (c1346 h st) (add 19 (c975 h st hn) (add 18 (c493 h) (add 2 (c815 h st hn) (add 17 (c966 h st) (add 0 (c6 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1348 : Cut (flags t) 131072 67108864 := propagate (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 9 (c1337 h st hn) (add 19 (c975 h st hn) (add 11 (c1345 h st hn) (add 18 (c493 h) (add 5 (c973 h st hn) (add 10 (c1347 h st hn) (add 4 (c651 h st) (add 2 (c30 h) (add 1 (c988 h st) (add 0 (c107 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1349 : Cut (flags t) 0 67108864 := propagate (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 13 (c1205 h st hn) (add 9 (c1337 h st hn) (add 6 (c1257 h st hn) (add 5 (c973 h st hn) (add 19 (c975 h st hn) (add 11 (c1345 h st hn) (add 18 (c493 h) (add 25 (c1346 h st) (add 10 (c1347 h st hn) (add 4 (c651 h st) (add 17 (c1348 h st hn) (add 27 (c970 h st) (add 34 (c195 h) (add 0 (c530 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1350 : Cut (flags t) 787504 131076 := propagate (add 12 (c1206 h st hn) (add 20 (c1338 h st hn) (add 9 (c1337 h st hn) (add 33 (c1307 h st hn) (add 26 (c1349 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 27 (c256 h) (add 25 (c650 h st) (add 1 (c133 h) (add 11 (c141 h) (add 34 (c1092 h st) (add 0 (c997 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1351 : Cut (flags t) 263168 20 := propagate (add 9 (c1337 h st hn) (add 13 (c1205 h st hn) (add 11 (c651 h st) (add 1 (c122 h) (add 0 (c123 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1352 : Cut (flags t) 263216 17348298756 := propagate (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 26 (c1349 h st hn) (add 9 (c1337 h st hn) (add 20 (c1338 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 1 (c993 h st hn) (add 0 (c992 h st hn) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c1353 : Cut (flags t) 263200 131076 := propagate (add 6 (c1257 h st hn) (add 26 (c1349 h st hn) (add 13 (c1205 h st hn) (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 9 (c1337 h st hn) (add 27 (c256 h) (add 25 (c650 h st) (add 4 (c1351 h st hn) (add 34 (c1092 h st) (add 19 (c1350 h st hn) (add 11 (c124 h) (add 0 (c1352 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1354 : Cut (flags t) 263168 131076 := propagate (add 12 (c1206 h st hn) (add 26 (c1349 h st hn) (add 33 (c1307 h st hn) (add 13 (c1205 h st hn) (add 20 (c1338 h st hn) (add 9 (c1337 h st hn) (add 6 (c1257 h st hn) (add 27 (c256 h) (add 25 (c650 h st) (add 4 (c1351 h st hn) (add 34 (c1092 h st) (add 5 (c1353 h st hn) (add 19 (c972 h st hn) (add 1 (c125 h) (add 11 (c104 h) (add 0 (c996 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1355 : Cut (flags t) 1024 131076 := propagate (add 12 (c1206 h st hn) (add 9 (c1337 h st hn) (add 33 (c1307 h st hn) (add 20 (c1338 h st hn) (add 26 (c1349 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 27 (c256 h) (add 25 (c650 h st) (add 18 (c1354 h st hn) (add 19 (c5 h) (add 11 (c493 h) (add 1 (c123 h) (add 4 (c981 h st) (add 34 (c51 h) (add 5 (c125 h) (add 0 (c995 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1356 : Cut (flags t) 1024 4 := propagate (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 26 (c1349 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 9 (c1337 h st hn) (add 25 (c650 h st) (add 17 (c1355 h st hn) (add 19 (c40 h) (add 1 (c988 h st) (add 5 (c972 h st hn) (add 11 (c123 h) (add 18 (c357 h) (add 4 (c651 h st) (add 0 (c492 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1357 : Cut (flags t) 132096 0 := propagate (add 26 (c1349 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 9 (c1337 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 2 (c1356 h st hn) (add 25 (c650 h st) (add 19 (c40 h) (add 18 (c6 h) (add 5 (c972 h st hn) (add 4 (c656 h st) (add 11 (c357 h) (add 0 (c983 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1358 : Cut (flags t) 1072 786432 := propagate (add 12 (c1206 h st hn) (add 20 (c1338 h st hn) (add 33 (c1307 h st hn) (add 26 (c1349 h st hn) (add 13 (c1205 h st hn) (add 9 (c1337 h st hn) (add 6 (c1257 h st hn) (add 17 (c1357 h st hn) (add 2 (c1356 h st hn) (add 1 (c349 h) (add 27 (c256 h) (add 25 (c650 h st) (add 11 (c84 h st) (add 34 (c1109 h st hn) (add 0 (c990 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1359 : Cut (flags t) 1024 262160 := propagate (add 26 (c1349 h st hn) (add 33 (c1307 h st hn) (add 17 (c1357 h st hn) (add 11 (c651 h st) (add 0 (c981 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1360 : Cut (flags t) 1056 262144 := propagate (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 9 (c1337 h st hn) (add 6 (c1257 h st hn) (add 26 (c1349 h st hn) (add 4 (c1359 h st hn) (add 2 (c1356 h st hn) (add 11 (c84 h st) (add 19 (c1358 h st hn) (add 0 (c128 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c1361 : Cut (flags t) 1024 262144 := propagate (add 12 (c1206 h st hn) (add 20 (c1338 h st hn) (add 26 (c1349 h st hn) (add 33 (c1307 h st hn) (add 13 (c1205 h st hn) (add 9 (c1337 h st hn) (add 6 (c1257 h st hn) (add 17 (c1357 h st hn) (add 2 (c1356 h st hn) (add 1 (c349 h) (add 27 (c256 h) (add 25 (c650 h st) (add 4 (c1359 h st hn) (add 5 (c1360 h st hn) (add 19 (c146 h) (add 34 (c1108 h st hn) (add 11 (c95 h st) (add 0 (c994 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1362 : Cut (flags t) 265220 0 := propagate (add 9 (c1337 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 26 (c1349 h st hn) (add 19 (c140 h) (add 0 (c124 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c1363 : Cut (flags t) 1024 0 := propagate (add 2 (c1356 h st hn) (add 18 (c1361 h st hn) (add 4 (c502 h) (add 11 (c651 h st) (add 0 (c1362 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1364 : Cut (flags t) 262148 0 := propagate (add 33 (c1307 h st hn) (add 6 (c1257 h st hn) (add 13 (c1205 h st hn) (add 26 (c1349 h st hn) (add 9 (c1337 h st hn) (add 20 (c1338 h st hn) (add 10 (c1363 h st hn) (add 4 (c502 h) (add 17 (c6 h) (add 27 (c182 h) (add 25 (c13 h) (add 19 (c227 h) (add 34 (c553 h) (add 11 (c254 h) (add 0 (c15 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1365 : Cut (flags t) 262144 0 := propagate (add 12 (c1206 h st hn) (add 10 (c1363 h st hn) (add 13 (c1205 h st hn) (add 2 (c815 h st hn) (add 0 (c1364 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1366 : Cut (flags t) 0 131088 := propagate (add 9 (c1337 h st hn) (add 13 (c1205 h st hn) (add 10 (c1363 h st hn) (add 20 (c1338 h st hn) (add 33 (c1307 h st hn) (add 18 (c1365 h st hn) (add 27 (c182 h) (add 25 (c209 h) (add 34 (c593 h) (add 0 (c16 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c1367 : Cut (flags t) 524292 16 := propagate (add 26 (c1349 h st hn) (add 17 (c1366 h st hn) (add 5 (c43 h) (add 25 (c1318 h st hn) (add 0 (c1016 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1368 : Cut (flags t) 526356 17213554722 := propagate (add 10 (c1363 h st hn) (add 13 (c1205 h st hn) (add 9 (c1337 h st hn) (add 6 (c1257 h st hn) (add 26 (c1349 h st hn) (add 33 (c1307 h st hn) (add 20 (c1338 h st hn) (add 12 (c1206 h st hn) (add 18 (c1365 h st hn) (add 27 (c1032 h st hn) (add 0 (c182 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1369 : Cut (flags t) 524292 0 := propagate (add 18 (c1365 h st hn) (add 9 (c1337 h st hn) (add 10 (c1363 h st hn) (add 12 (c1206 h st hn) (add 6 (c1257 h st hn) (add 33 (c1307 h st hn) (add 26 (c1349 h st hn) (add 11 (c493 h) (add 1 (c349 h) (add 4 (c1367 h st hn) (add 25 (c116 h) (add 5 (c80 h st) (add 34 (c1108 h st hn) (add 17 (c1318 h st hn) (add 0 (c1368 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1370 : Cut (flags t) 524304 0 := propagate (add 10 (c1363 h st hn) (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 18 (c1365 h st hn) (add 20 (c1338 h st hn) (add 9 (c1337 h st hn) (add 26 (c1349 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 2 (c1369 h st hn) (add 11 (c493 h) (add 25 (c116 h) (add 34 (c485 h) (add 1 (c104 h) (add 17 (c1318 h st hn) (add 5 (c125 h) (add 27 (c182 h) (add 0 (c1033 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1371 : Cut (flags t) 524288 0 := propagate (add 33 (c1307 h st hn) (add 18 (c1365 h st hn) (add 9 (c1337 h st hn) (add 13 (c1205 h st hn) (add 26 (c1349 h st hn) (add 6 (c1257 h st hn) (add 20 (c1338 h st hn) (add 11 (c493 h) (add 4 (c1370 h st hn) (add 17 (c1366 h st hn) (add 25 (c1318 h st hn) (add 5 (c1016 h st) (add 27 (c13 h) (add 34 (c522 h) (add 0 (c117 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1372 : Cut (flags t) 0 32 := propagate (add 19 (c1371 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 0 (c972 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1373 : Cut (flags t) 33685504 17179869184 := propagate (add 26 (c1349 h st hn) (add 20 (c1338 h st hn) (add 27 (c117 h) (add 0 (c13 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c1374 : Cut (flags t) 131072 16 := propagate (add 18 (c1365 h st hn) (add 33 (c1307 h st hn) (add 12 (c1206 h st hn) (add 13 (c1205 h st hn) (add 19 (c1371 h st hn) (add 9 (c1337 h st hn) (add 10 (c1363 h st hn) (add 11 (c979 h st) (add 34 (c1109 h st hn) (add 25 (c16 h) (add 0 (c1373 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1375 : Cut (flags t) 0 16 := propagate (add 17 (c1366 h st hn) (add 0 (c1374 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1376 : Cut (flags t) 33554432 0 := propagate (add 4 (c1375 h st hn) (add 0 (c116 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c1377 : Cut (flags t) 4 0 := propagate (add 4 (c1375 h st hn) (add 5 (c1372 h st hn) (add 12 (c1206 h st hn) (add 10 (c1363 h st hn) (add 0 (c80 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1378 : Cut (flags t) 17179869184 0 := propagate (add 4 (c1375 h st hn) (add 20 (c1338 h st hn) (add 6 (c1257 h st hn) (add 18 (c1365 h st hn) (add 2 (c1377 h st hn) (add 0 (c485 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c1379 : Cut (flags t) 0 131072 := propagate (add 2 (c1377 h st hn) (add 19 (c1371 h st hn) (add 18 (c1365 h st hn) (add 20 (c1338 h st hn) (add 0 (c5 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1380 : Cut (flags t) 0 2048 := propagate (add 34 (c1378 h st hn) (add 13 (c1205 h st hn) (add 18 (c1365 h st hn) (add 9 (c1337 h st hn) (add 0 (c275 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1381 : Cut (flags t) 2 0 := propagate (add 11 (c1380 h st hn) (add 13 (c1205 h st hn) (add 6 (c1257 h st hn) (add 4 (c1375 h st hn) (add 0 (c104 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c1382 : Cut (flags t) 0 134217728 := propagate (add 1 (c1381 h st hn) (add 6 (c1257 h st hn) (add 5 (c1372 h st hn) (add 19 (c1371 h st hn) (add 13 (c1205 h st hn) (add 34 (c1378 h st hn) (add 26 (c1349 h st hn) (add 4 (c1375 h st hn) (add 17 (c1379 h st hn) (add 2 (c1377 h st hn) (add 25 (c1376 h st hn) (add 20 (c1338 h st hn) (add 33 (c1307 h st hn) (add 9 (c1337 h st hn) (add 12 (c1206 h st hn) (add 11 (c1380 h st hn) (add 10 (c1363 h st hn) (add 18 (c1365 h st hn) (add 0 (c991 h st hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c1383 : Cut (flags t) 0 0 := propagate (add 27 (c1382 h st hn) (add 1 (c1381 h st hn) (add 6 (c1257 h st hn) (add 2 (c1377 h st hn) (add 11 (c1380 h st hn) (add 13 (c1205 h st hn) (add 5 (c1372 h st hn) (add 26 (c1349 h st hn) (add 34 (c1378 h st hn) (add 9 (c1337 h st hn) (add 4 (c1375 h st hn) (add 25 (c1376 h st hn) (add 20 (c1338 h st hn) (add 19 (c1371 h st hn) (add 17 (c1379 h st hn) (add 12 (c1206 h st hn) (add 33 (c1307 h st hn) (add 10 (c1363 h st hn) (add 18 (c1365 h st hn) (add 0 (c1028 h st hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st in
theorem cover : Canon 16 t := by
  by_contra hn
  exact c1383 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K16
