module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K20
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 20 t) (st : Stable 20 t) (hn : ¬ Canon 20 t)
include h in
private theorem c0 : Cut (flags t) 0 126 := h.rowCut 0 (by decide +kernel)
include h in
private theorem c1 : Cut (flags t) 0 7682 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c2 : Cut (flags t) 0 11778 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c3 : Cut (flags t) 0 13826 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c4 : Cut (flags t) 0 14850 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c5 : Cut (flags t) 0 15362 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c6 : Cut (flags t) 12800 0 := h.colCut 1 1 (by decide +kernel)
include h in
private theorem c7 : Cut (flags t) 0 918020 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c8 : Cut (flags t) 0 1442308 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c9 : Cut (flags t) 0 1704452 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c10 : Cut (flags t) 0 1835524 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c11 : Cut (flags t) 0 1966084 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c12 : Cut (flags t) 0 1966592 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c13 : Cut (flags t) 131588 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 262660 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 393220 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 393728 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 0 100795400 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 0 167904264 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 0 201458696 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 0 234882056 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 0 235012104 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 33686528 0 := h.colCut 3 0 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 234881024 0 := h.colCut 3 2 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 0 8623753232 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 0 17213687824 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 0 25770067984 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 0 25803360272 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 0 25803620368 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 0 25803622400 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c30 : Cut (flags t) 264208 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c31 : Cut (flags t) 33818624 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c32 : Cut (flags t) 0 8657571872 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 0 2199090892832 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c34 : Cut (flags t) 0 2207613718560 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c35 : Cut (flags t) 0 2207680303136 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c36 : Cut (flags t) 0 2207680823328 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c37 : Cut (flags t) 0 2207680827392 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c38 : Cut (flags t) 2199023783936 0 := h.colCut 5 1 (by decide +kernel)
include h in
private theorem c39 : Cut (flags t) 2207680299008 0 := h.colCut 5 2 (by decide +kernel)
include h in
private theorem c40 : Cut (flags t) 0 2199158530112 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c41 : Cut (flags t) 0 2216338391104 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c42 : Cut (flags t) 0 2216338399232 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c43 : Cut (flags t) 17315143744 0 := h.colCut 6 0 (by decide +kernel)
include h in
private theorem c44 : Cut (flags t) 2199024312320 0 := h.colCut 6 1 (by decide +kernel)
include h in
private theorem c45 : Cut (flags t) 2216337342464 0 := h.colCut 6 2 (by decide +kernel)
include h in
private theorem c46 : Cut (flags t) 12386 0 := h.pairCut 0 1 (by decide +kernel)
include h in
private theorem c47 : Cut (flags t) 1453056 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c48 : Cut (flags t) 132608 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c49 : Cut (flags t) 1057280 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c50 : Cut (flags t) 101580800 0 := h.pairCut 2 3 (by decide +kernel)
include h in
private theorem c51 : Cut (flags t) 17315528704 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c52 : Cut (flags t) 8657439744 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c53 : Cut (flags t) 33557504 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c54 : Cut (flags t) 33947648 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c55 : Cut (flags t) 8690597888 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c56 : Cut (flags t) 17181179984 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c57 : Cut (flags t) 17181190144 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c58 : Cut (flags t) 1585248 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c59 : Cut (flags t) 201338976 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c60 : Cut (flags t) 25769816160 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c61 : Cut (flags t) 2199023255648 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c62 : Cut (flags t) 2199023267840 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c63 : Cut (flags t) 2199024828416 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c64 : Cut (flags t) 2199224582144 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c65 : Cut (flags t) 2224793059328 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c66 : Cut (flags t) 32 64 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c67 : Cut (flags t) 4192 8192 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c68 : Cut (flags t) 4096 8288 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c69 : Cut (flags t) 536672 1048576 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c70 : Cut (flags t) 524384 1060864 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c71 : Cut (flags t) 524288 1060960 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c72 : Cut (flags t) 67121248 135790592 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c73 : Cut (flags t) 67108960 135802880 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c74 : Cut (flags t) 8589946976 17382768640 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c75 : Cut (flags t) 8 16 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c76 : Cut (flags t) 1024 2072 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c77 : Cut (flags t) 134144 262168 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c78 : Cut (flags t) 131072 265240 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c79 : Cut (flags t) 67505152 8589934616 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c80 : Cut (flags t) 67502080 8589937688 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c81 : Cut (flags t) 67108864 8590330904 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c82 : Cut (flags t) 134614016 25769803800 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c83 : Cut (flags t) 2 4 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c84 : Cut (flags t) 1024 131078 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c85 : Cut (flags t) 3072 262150 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c86 : Cut (flags t) 2048 393222 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c87 : Cut (flags t) 4096 917510 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c88 : Cut (flags t) 5120 786438 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c89 : Cut (flags t) 11264 1572870 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c90 : Cut (flags t) 13312 1310726 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c91 : Cut (flags t) 8590599264 17382512646 := symCut h.toModel st (![0,2,1,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c92 : Cut (flags t) 6144 786462 := symCut h.toModel st (![0,2,1,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c93 : Cut (flags t) 14336 1310750 := symCut h.toModel st (![0,2,1,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c94 : Cut (flags t) 10240 1835038 := symCut h.toModel st (![0,2,1,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c95 : Cut (flags t) 68298752 8590726174 := symCut h.toModel st (![0,2,1,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c96 : Cut (flags t) 2 8 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c97 : Cut (flags t) 4 24 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c98 : Cut (flags t) 532 33554442 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c99 : Cut (flags t) 512 33554462 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c100 : Cut (flags t) 2068 33685514 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c101 : Cut (flags t) 2048 33685534 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c102 : Cut (flags t) 6164 100663306 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c103 : Cut (flags t) 4116 100794378 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c104 : Cut (flags t) 6144 100663326 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c105 : Cut (flags t) 10260 234881034 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c106 : Cut (flags t) 10240 234881054 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c107 : Cut (flags t) 14356 167772170 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c108 : Cut (flags t) 14336 167772190 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c109 : Cut (flags t) 657408 8824815646 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c110 : Cut (flags t) 665620 8690597898 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c111 : Cut (flags t) 665600 8690597918 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c112 : Cut (flags t) 532992 8657176606 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c113 : Cut (flags t) 669716 8623489034 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c114 : Cut (flags t) 657428 8824815626 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c115 : Cut (flags t) 1185792 25937575966 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c116 : Cut (flags t) 1053184 25904154654 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c117 : Cut (flags t) 1193984 25803358238 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c118 : Cut (flags t) 8704 25770065950 := symCut h.toModel st (![0,4,3,2,1,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c119 : Cut (flags t) 134883424 25771119646 := symCut h.toModel st (![0,2,1,4,3,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c120 : Cut (flags t) 532500 17347774570 := symCut h.toModel st (![0,3,4,1,2,6,5]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c121 : Cut (flags t) 1581076 8757839978 := symCut h.toModel st (![0,3,4,1,2,6,5]) (![0,2,1]) (by decide +kernel)
include h in
private theorem c122 : Cut (flags t) 24 0 := h.momentCut {0,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c123 : Cut (flags t) 393216 17315135488 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c124 : Cut (flags t) 1455216 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c125 : Cut (flags t) 528384 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c126 : Cut (flags t) 1975408 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c127 : Cut (flags t) 33554448 0 := h.momentCut {0,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c128 : Cut (flags t) 33685504 17315135488 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c129 : Cut (flags t) 1572864 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c130 : Cut (flags t) 67250292 2224962672138 := reject hn (by decide +kernel)
include h in
private theorem c131 : Cut (flags t) 2560 8590462976 := h.momentCut {1,2,4} {0} (1) (by decide +kernel)
include h in
private theorem c132 : Cut (flags t) 262164 0 := h.momentCut {0,2,4} {0} (1) (by decide +kernel)
include h in
private theorem c133 : Cut (flags t) 2064 8589938720 := h.momentCut {0,1,4} {0} (1) (by decide +kernel)
include h in
private theorem c134 : Cut (flags t) 67764224 5632 := h.momentCut {2,3,5} {2} (1) (by decide +kernel)
include h in
private theorem c135 : Cut (flags t) 67775088 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c136 : Cut (flags t) 68294736 2224961627694 := reject hn (by decide +kernel)
include h in
private theorem c137 : Cut (flags t) 4608 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include hn in
private theorem c138 : Cut (flags t) 68298864 2224961623566 := reject hn (by decide +kernel)
include h in
private theorem c139 : Cut (flags t) 12288 98 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c140 : Cut (flags t) 68302928 2224961619502 := reject hn (by decide +kernel)
include hn in
private theorem c141 : Cut (flags t) 68302960 2224961619470 := reject hn (by decide +kernel)
include h in
private theorem c142 : Cut (flags t) 67245056 0 := h.momentCut {1,2,3,5} ∅ (1) (by decide +kernel)
include h in
private theorem c143 : Cut (flags t) 68559984 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c144 : Cut (flags t) 12288 25769805824 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c145 : Cut (flags t) 68812800 0 := h.momentCut {2,3,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c146 : Cut (flags t) 100663296 7168 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c147 : Cut (flags t) 134883440 2224895038990 := reject hn (by decide +kernel)
include h in
private theorem c148 : Cut (flags t) 134883952 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c149 : Cut (flags t) 135405568 0 := h.momentCut {1,2,3,6} ∅ (1) (by decide +kernel)
include h in
private theorem c150 : Cut (flags t) 20 8590458912 := h.momentCut {0,2,4} {0} (1) (by decide +kernel)
include h in
private theorem c151 : Cut (flags t) 201468020 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c152 : Cut (flags t) 201326592 1703936 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c153 : Cut (flags t) 264192 17180925952 := h.momentCut {1,2,4} {0} (1) (by decide +kernel)
include h in
private theorem c154 : Cut (flags t) 264192 8590462976 := h.momentCut {1,2,4} {0} (1) (by decide +kernel)
include hn in
private theorem c155 : Cut (flags t) 201734208 2224828188222 := reject hn (by decide +kernel)
include h in
private theorem c156 : Cut (flags t) 201988180 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c157 : Cut (flags t) 201326592 104 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c158 : Cut (flags t) 524800 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include hn in
private theorem c159 : Cut (flags t) 202121840 2224827800590 := reject hn (by decide +kernel)
include h in
private theorem c160 : Cut (flags t) 202506240 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c161 : Cut (flags t) 132096 67637248 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c162 : Cut (flags t) 131076 67633184 := h.momentCut {0,2,3} {0} (1) (by decide +kernel)
include hn in
private theorem c163 : Cut (flags t) 8590599248 2216439323182 := reject hn (by decide +kernel)
include hn in
private theorem c164 : Cut (flags t) 8590599252 2216439323178 := reject hn (by decide +kernel)
include h in
private theorem c165 : Cut (flags t) 8590599284 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c166 : Cut (flags t) 8590603348 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c167 : Cut (flags t) 8591381584 2216438540846 := reject hn (by decide +kernel)
include h in
private theorem c168 : Cut (flags t) 8591389776 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c169 : Cut (flags t) 8591643732 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c170 : Cut (flags t) 1056768 17180133376 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c171 : Cut (flags t) 8591769600 0 := h.momentCut {2,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c172 : Cut (flags t) 33688064 0 := h.momentCut {1,2,3,4} {0} (1) (by decide +kernel)
include hn in
private theorem c173 : Cut (flags t) 8624679008 2216405243422 := reject hn (by decide +kernel)
include h in
private theorem c174 : Cut (flags t) 8623489024 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c175 : Cut (flags t) 8625203296 2216404719134 := reject hn (by decide +kernel)
include h in
private theorem c176 : Cut (flags t) 8657043456 7168 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c177 : Cut (flags t) 8657183828 2216372738602 := reject hn (by decide +kernel)
include hn in
private theorem c178 : Cut (flags t) 8657184852 2216372737578 := reject hn (by decide +kernel)
include hn in
private theorem c179 : Cut (flags t) 8657185360 2216372737070 := reject hn (by decide +kernel)
include h in
private theorem c180 : Cut (flags t) 67251284 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c181 : Cut (flags t) 8657186900 2216372735530 := reject hn (by decide +kernel)
include hn in
private theorem c182 : Cut (flags t) 8657577044 2216372345386 := reject hn (by decide +kernel)
include h in
private theorem c183 : Cut (flags t) 8657698816 0 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c184 : Cut (flags t) 8657048576 0 := h.momentCut {1,3,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c185 : Cut (flags t) 8658225744 2216371696686 := reject hn (by decide +kernel)
include h in
private theorem c186 : Cut (flags t) 68291668 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c187 : Cut (flags t) 8657049600 0 := h.momentCut {1,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c188 : Cut (flags t) 1056768 70 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c189 : Cut (flags t) 8658233364 2216371689066 := reject hn (by decide +kernel)
include h in
private theorem c190 : Cut (flags t) 8657043456 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c191 : Cut (flags t) 8658233424 2216371689006 := reject hn (by decide +kernel)
include hn in
private theorem c192 : Cut (flags t) 8658233440 2216371688990 := reject hn (by decide +kernel)
include h in
private theorem c193 : Cut (flags t) 8657043504 0 := h.momentCut {0,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c194 : Cut (flags t) 8658494544 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c195 : Cut (flags t) 8658495584 2216371426846 := reject hn (by decide +kernel)
include hn in
private theorem c196 : Cut (flags t) 8658497616 2216371424814 := reject hn (by decide +kernel)
include h in
private theorem c197 : Cut (flags t) 8658497632 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c198 : Cut (flags t) 2560 17180925952 := h.momentCut {1,2,4} {0} (1) (by decide +kernel)
include h in
private theorem c199 : Cut (flags t) 8704 17180133376 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c200 : Cut (flags t) 8589938736 100664328 := h.momentCut {0,1,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c201 : Cut (flags t) 8724550736 2216305371694 := reject hn (by decide +kernel)
include hn in
private theorem c202 : Cut (flags t) 8724555872 2216305366558 := reject hn (by decide +kernel)
include hn in
private theorem c203 : Cut (flags t) 8724557888 2216305364542 := reject hn (by decide +kernel)
include hn in
private theorem c204 : Cut (flags t) 8724557904 2216305364526 := reject hn (by decide +kernel)
include hn in
private theorem c205 : Cut (flags t) 8724557920 2216305364510 := reject hn (by decide +kernel)
include h in
private theorem c206 : Cut (flags t) 8724558928 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c207 : Cut (flags t) 20 17180917824 := h.momentCut {0,2,4} {0} (1) (by decide +kernel)
include h in
private theorem c208 : Cut (flags t) 134226944 1180160 := h.momentCut {1,3,6} {2} (1) (by decide +kernel)
include h in
private theorem c209 : Cut (flags t) 134876244 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c210 : Cut (flags t) 8724812884 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c211 : Cut (flags t) 134358016 0 := h.momentCut {1,2,3,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c212 : Cut (flags t) 8724817936 2216305104494 := reject hn (by decide +kernel)
include hn in
private theorem c213 : Cut (flags t) 8724817984 2216305104446 := reject hn (by decide +kernel)
include hn in
private theorem c214 : Cut (flags t) 8724818000 2216305104430 := reject hn (by decide +kernel)
include h in
private theorem c215 : Cut (flags t) 8724818004 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c216 : Cut (flags t) 8724818016 2216305104414 := reject hn (by decide +kernel)
include h in
private theorem c217 : Cut (flags t) 8589936688 100664328 := h.momentCut {0,1,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c218 : Cut (flags t) 8724820052 2216305102378 := reject hn (by decide +kernel)
include h in
private theorem c219 : Cut (flags t) 8590852096 0 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c220 : Cut (flags t) 135397376 9728 := h.momentCut {2,3,6} {2} (1) (by decide +kernel)
include h in
private theorem c221 : Cut (flags t) 8725599312 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c222 : Cut (flags t) 135924756 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c223 : Cut (flags t) 8623489024 7168 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c224 : Cut (flags t) 8758372448 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c225 : Cut (flags t) 8759029856 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c226 : Cut (flags t) 201460820 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c227 : Cut (flags t) 8791402580 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c228 : Cut (flags t) 8791403088 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c229 : Cut (flags t) 8791404628 2216238517802 := reject hn (by decide +kernel)
include h in
private theorem c230 : Cut (flags t) 8791664736 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c231 : Cut (flags t) 8791666768 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c232 : Cut (flags t) 8791797844 2216238124586 := reject hn (by decide +kernel)
include h in
private theorem c233 : Cut (flags t) 8792584272 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c234 : Cut (flags t) 17180013684 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c235 : Cut (flags t) 528384 8590198784 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c236 : Cut (flags t) 17179869264 1310724 := h.momentCut {0,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c237 : Cut (flags t) 17179869296 234881032 := h.momentCut {0,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c238 : Cut (flags t) 17213433856 0 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c239 : Cut (flags t) 17247118452 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c240 : Cut (flags t) 17247377472 2207782544958 := reject hn (by decide +kernel)
include h in
private theorem c241 : Cut (flags t) 17247380592 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c242 : Cut (flags t) 262160 8590458912 := h.momentCut {0,2,4} {0} (1) (by decide +kernel)
include hn in
private theorem c243 : Cut (flags t) 17247511572 2207782410858 := reject hn (by decide +kernel)
include h in
private theorem c244 : Cut (flags t) 17179869264 2207613190176 := h.momentCut {0,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c245 : Cut (flags t) 67765248 0 := h.momentCut {1,2,3,5} ∅ (1) (by decide +kernel)
include h in
private theorem c246 : Cut (flags t) 1056836 0 := h.momentCut {0,1,2,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c247 : Cut (flags t) 17248167024 2207781755406 := reject hn (by decide +kernel)
include h in
private theorem c248 : Cut (flags t) 17179877456 167773192 := h.momentCut {0,1,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c249 : Cut (flags t) 17181310976 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c250 : Cut (flags t) 17214734336 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c251 : Cut (flags t) 17314086992 0 := h.momentCut {0,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c252 : Cut (flags t) 393216 8657567744 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include hn in
private theorem c253 : Cut (flags t) 17381595200 2207648327230 := reject hn (by decide +kernel)
include h in
private theorem c254 : Cut (flags t) 17381603392 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c255 : Cut (flags t) 132096 135274496 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c256 : Cut (flags t) 25770210384 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c257 : Cut (flags t) 25770468368 2199259454062 := reject hn (by decide +kernel)
include h in
private theorem c258 : Cut (flags t) 131076 135266368 := h.momentCut {0,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c259 : Cut (flags t) 8591641620 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c260 : Cut (flags t) 25771516948 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c261 : Cut (flags t) 25769803856 234881032 := h.momentCut {0,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c262 : Cut (flags t) 25837053012 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c263 : Cut (flags t) 25769814016 0 := h.momentCut {1,4,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c264 : Cut (flags t) 25837315088 2199192607342 := reject hn (by decide +kernel)
include h in
private theorem c265 : Cut (flags t) 25837315152 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c266 : Cut (flags t) 25837446164 2199192476266 := reject hn (by decide +kernel)
include h in
private theorem c267 : Cut (flags t) 17179869268 167903240 := h.momentCut {0,2,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c268 : Cut (flags t) 8657043456 917504 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c269 : Cut (flags t) 1049088 70 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c270 : Cut (flags t) 25838094928 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c271 : Cut (flags t) 8658226196 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c272 : Cut (flags t) 25838101524 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c273 : Cut (flags t) 25838101584 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c274 : Cut (flags t) 25838494740 2199191427690 := reject hn (by decide +kernel)
include hn in
private theorem c275 : Cut (flags t) 25904427072 2199125495358 := reject hn (by decide +kernel)
include h in
private theorem c276 : Cut (flags t) 17314096128 0 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c277 : Cut (flags t) 2199024304128 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c278 : Cut (flags t) 2199023779840 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c279 : Cut (flags t) 2207613854800 17416067630 := reject hn (by decide +kernel)
include hn in
private theorem c280 : Cut (flags t) 2207613854804 17416067626 := reject hn (by decide +kernel)
include hn in
private theorem c281 : Cut (flags t) 2207614637136 17415285294 := reject hn (by decide +kernel)
include h in
private theorem c282 : Cut (flags t) 2199023255552 96 := h.momentCut {5,6} {1,2} (1) (by decide +kernel)
include h in
private theorem c283 : Cut (flags t) 2207613190144 1835008 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c284 : Cut (flags t) 2207747806288 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c285 : Cut (flags t) 2207747811392 17282111038 := reject hn (by decide +kernel)
include hn in
private theorem c286 : Cut (flags t) 2207748073536 17281848894 := reject hn (by decide +kernel)
include h in
private theorem c287 : Cut (flags t) 2207748073552 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c288 : Cut (flags t) 2199158652928 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c289 : Cut (flags t) 2216203124816 234881032 := h.momentCut {0,4,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c290 : Cut (flags t) 2216270633024 8759289406 := reject hn (by decide +kernel)
include h in
private theorem c291 : Cut (flags t) 2216271419472 0 := h.weightCut 2 (by decide +kernel)
include h st in
private theorem c292 : Cut (flags t) 33685504 794624 := propagate (add 4 (c127 h) (add 3 (c75 h st) (add 1 (c96 h st) (add 2 (c97 h st) (add 10 (c22 h) (add 11 (c78 h st) (add 9 (c172 h) (add 12 (c92 h st) (add 0 (c3 h) (nil (flags t))))))))))) (by decide +kernel)
include h st in
private theorem c293 : Cut (flags t) 2216304836608 0 := propagate (add 4 (c127 h) (add 3 (c75 h st) (add 1 (c96 h st) (add 2 (c97 h st) (add 33 (c65 h) (add 13 (c44 h) (add 19 (c63 h) (add 18 (c250 h) (add 17 (c292 h st) (add 10 (c84 h st) (add 11 (c86 h st) (add 0 (c81 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c294 : Cut (flags t) 33554432 1835008 := propagate (add 4 (c127 h) (add 3 (c75 h st) (add 2 (c97 h st) (add 9 (c10 h) (add 17 (c11 h) (add 10 (c48 h) (add 11 (c172 h) (add 0 (c78 h st) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c295 : Cut (flags t) 2199023255584 0 := propagate (add 6 (c61 h) (add 0 (c66 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c296 : Cut (flags t) 100663296 1572896 := propagate (add 4 (c127 h) (add 3 (c75 h st) (add 1 (c96 h st) (add 2 (c97 h st) (add 18 (c294 h st) (add 11 (c31 h) (add 17 (c54 h) (add 10 (c76 h st) (add 12 (c146 h) (add 9 (c9 h) (add 0 (c137 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c297 : Cut (flags t) 101449728 4096 := propagate (add 4 (c127 h) (add 3 (c75 h st) (add 1 (c96 h st) (add 2 (c97 h st) (add 17 (c50 h) (add 11 (c31 h) (add 10 (c84 h st) (add 0 (c146 h) (nil (flags t)))))))))) (by decide +kernel)
include h in
private theorem c298 : Cut (flags t) 67764224 4608 := propagate (add 10 (c134 h) (add 0 (c245 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c299 : Cut (flags t) 2216303788032 0 := propagate (add 5 (c295 h st) (add 4 (c127 h) (add 3 (c75 h st) (add 2 (c97 h st) (add 1 (c96 h st) (add 20 (c293 h st) (add 19 (c296 h st) (add 12 (c125 h) (add 9 (c158 h) (add 18 (c297 h st) (add 17 (c8 h) (add 0 (c298 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c300 : Cut (flags t) 67764224 4128 := propagate (add 9 (c298 h) (add 2 (c13 h) (add 1 (c83 h st) (add 0 (c158 h) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c301 : Cut (flags t) 524800 36 := propagate (add 1 (c83 h st) (add 0 (c158 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c302 : Cut (flags t) 4 16 := propagate (add 3 (c75 h st) (add 0 (c97 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c303 : Cut (flags t) 17179869252 167903232 := propagate (add 4 (c302 h st) (add 3 (c122 h) (add 0 (c267 h) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c304 : Cut (flags t) 2216270757888 0 := propagate (add 25 (c299 h st) (add 27 (c45 h) (add 5 (c295 h st) (add 6 (c282 h) (add 20 (c63 h) (add 12 (c38 h) (add 17 (c300 h st) (add 2 (c303 h st) (add 1 (c83 h st) (add 9 (c301 h st) (add 10 (c84 h st) (add 18 (c8 h) (add 3 (c18 h) (add 11 (c1 h) (add 4 (c30 h) (add 0 (c75 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c305 : Cut (flags t) 0 167903244 := propagate (add 1 (c83 h st) (add 10 (c84 h st) (add 0 (c18 h) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c306 : Cut (flags t) 2199023255552 8590464532 := propagate (add 3 (c75 h st) (add 1 (c83 h st) (add 11 (c1 h) (add 13 (c3 h) (add 18 (c154 h) (add 20 (c44 h) (add 0 (c94 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c307 : Cut (flags t) 2216270233600 1556 := propagate (add 27 (c45 h) (add 25 (c299 h st) (add 3 (c75 h st) (add 17 (c305 h st) (add 1 (c83 h st) (add 19 (c304 h st) (add 33 (c65 h) (add 5 (c295 h st) (add 6 (c282 h) (add 12 (c306 h st) (add 13 (c62 h) (add 11 (c2 h) (add 18 (c92 h st) (add 20 (c249 h) (add 0 (c290 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c308 : Cut (flags t) 2216270233600 532 := propagate (add 19 (c304 h st) (add 25 (c299 h st) (add 33 (c65 h) (add 27 (c45 h) (add 3 (c75 h st) (add 17 (c305 h st) (add 10 (c307 h st hn) (add 11 (c76 h st) (add 12 (c142 h) (add 18 (c154 h) (add 0 (c77 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c309 : Cut (flags t) 67240960 270852 := propagate (add 1 (c83 h st) (add 12 (c142 h) (add 11 (c85 h st) (add 0 (c4 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c310 : Cut (flags t) 2216270233600 516 := propagate (add 19 (c304 h st) (add 25 (c299 h st) (add 33 (c65 h) (add 27 (c45 h) (add 5 (c295 h st) (add 6 (c282 h) (add 1 (c83 h st) (add 4 (c308 h st hn) (add 3 (c122 h) (add 18 (c242 h) (add 17 (c305 h st) (add 20 (c10 h) (add 13 (c44 h) (add 10 (c309 h st) (add 12 (c3 h) (add 11 (c2 h) (add 0 (c291 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c311 : Cut (flags t) 4 8590458912 := propagate (add 4 (c150 h) (add 0 (c302 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c312 : Cut (flags t) 512 33554452 := propagate (add 1 (c83 h st) (add 3 (c75 h st) (add 0 (c99 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c313 : Cut (flags t) 2216270233600 0 := propagate (add 33 (c65 h) (add 27 (c45 h) (add 5 (c295 h st) (add 6 (c282 h) (add 25 (c299 h st) (add 19 (c304 h st) (add 2 (c311 h st) (add 1 (c83 h st) (add 9 (c310 h st hn) (add 12 (c137 h) (add 11 (c131 h) (add 4 (c312 h st) (add 3 (c122 h) (add 18 (c242 h) (add 17 (c305 h st) (add 20 (c236 h) (add 10 (c48 h) (add 13 (c44 h) (add 0 (c5 h) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c314 : Cut (flags t) 2216203124752 0 := propagate (add 26 (c313 h st hn) (add 27 (c45 h) (add 5 (c295 h st) (add 6 (c282 h) (add 3 (c122 h) (add 25 (c127 h) (add 0 (c289 h) (nil (flags t))))))))) (by decide +kernel)
include h st in
private theorem c315 : Cut (flags t) 0 8824815668 := propagate (add 1 (c83 h st) (add 3 (c75 h st) (add 10 (c20 h) (add 17 (c21 h) (add 11 (c76 h st) (add 19 (c109 h st) (add 12 (c104 h st) (add 0 (c32 h) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c316 : Cut (flags t) 33555456 16 := propagate (add 3 (c75 h st) (add 11 (c53 h) (add 0 (c76 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c317 : Cut (flags t) 2216236679168 524288 := propagate (add 4 (c314 h st hn) (add 3 (c75 h st) (add 26 (c313 h st hn) (add 27 (c45 h) (add 10 (c316 h st) (add 17 (c19 h) (add 18 (c54 h) (add 33 (c65 h) (add 5 (c295 h st) (add 12 (c32 h) (add 13 (c62 h) (add 0 (c292 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c318 : Cut (flags t) 2216203124736 4 := propagate (add 4 (c314 h st hn) (add 3 (c75 h st) (add 26 (c313 h st hn) (add 33 (c65 h) (add 27 (c45 h) (add 5 (c295 h st) (add 1 (c83 h st) (add 25 (c315 h st) (add 10 (c316 h st) (add 17 (c19 h) (add 18 (c54 h) (add 19 (c317 h st hn) (add 11 (c78 h st) (add 12 (c38 h) (add 9 (c301 h st) (add 13 (c238 h) (add 0 (c3 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c319 : Cut (flags t) 2216203124736 0 := propagate (add 4 (c314 h st hn) (add 3 (c75 h st) (add 2 (c318 h st hn) (add 0 (c97 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c320 : Cut (flags t) 2199056809984 8590196736 := propagate (add 34 (c319 h st hn) (add 20 (c277 h) (add 19 (c278 h) (add 0 (c294 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c321 : Cut (flags t) 2199057334272 16 := propagate (add 3 (c75 h st) (add 5 (c295 h st) (add 33 (c174 h) (add 18 (c320 h st hn) (add 11 (c31 h) (add 10 (c316 h st) (add 1 (c96 h st) (add 2 (c302 h st) (add 12 (c38 h) (add 9 (c301 h st) (add 0 (c1 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c322 : Cut (flags t) 2199056809984 67108880 := propagate (add 3 (c75 h st) (add 1 (c96 h st) (add 2 (c302 h st) (add 5 (c295 h st) (add 33 (c174 h) (add 10 (c316 h st) (add 18 (c320 h st hn) (add 11 (c31 h) (add 19 (c321 h st hn) (add 12 (c32 h) (add 9 (c137 h) (add 13 (c62 h) (add 0 (c2 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c323 : Cut (flags t) 2199023255552 8657043472 := propagate (add 2 (c302 h st) (add 25 (c322 h st hn) (add 9 (c312 h st) (add 3 (c75 h st) (add 1 (c96 h st) (add 34 (c319 h st hn) (add 5 (c295 h st) (add 11 (c27 h) (add 18 (c28 h) (add 27 (c315 h st) (add 12 (c104 h st) (add 17 (c101 h st) (add 10 (c82 h st) (add 19 (c32 h) (add 13 (c3 h) (add 0 (c111 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c324 : Cut (flags t) 2199023779840 67109904 := propagate (add 12 (c38 h) (add 20 (c63 h) (add 33 (c323 h st hn) (add 2 (c302 h st) (add 25 (c322 h st hn) (add 9 (c312 h st) (add 3 (c75 h st) (add 1 (c96 h st) (add 34 (c319 h st hn) (add 5 (c295 h st) (add 6 (c282 h) (add 27 (c20 h) (add 17 (c17 h) (add 13 (c3 h) (add 11 (c1 h) (add 18 (c219 h) (add 0 (c286 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c325 : Cut (flags t) 2199023779840 67108880 := propagate (add 33 (c323 h st hn) (add 3 (c75 h st) (add 1 (c96 h st) (add 2 (c302 h st) (add 10 (c324 h st hn) (add 11 (c76 h st) (add 17 (c84 h st) (add 18 (c77 h st) (add 0 (c219 h) (nil (flags t))))))))))) (by decide +kernel)
include h st in
private theorem c326 : Cut (flags t) 1024 101187600 := propagate (add 3 (c75 h st) (add 1 (c96 h st) (add 2 (c302 h st) (add 11 (c76 h st) (add 17 (c84 h st) (add 12 (c104 h st) (add 0 (c161 h) (nil (flags t))))))))) (by decide +kernel)
include h hn in
private theorem c327 : Cut (flags t) 2207747803200 17282111038 := propagate (add 13 (c285 hn) (add 0 (c153 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c328 : Cut (flags t) 2199023257600 67108880 := propagate (add 19 (c325 h st hn) (add 33 (c323 h st hn) (add 3 (c75 h st) (add 25 (c322 h st hn) (add 10 (c326 h st) (add 17 (c17 h) (add 27 (c20 h) (add 20 (c288 h) (add 18 (c283 h) (add 2 (c302 h st) (add 9 (c312 h st) (add 1 (c96 h st) (add 34 (c319 h st hn) (add 5 (c295 h st) (add 6 (c282 h) (add 12 (c104 h st) (add 0 (c327 h hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c329 : Cut (flags t) 2199023255552 67108880 := propagate (add 3 (c75 h st) (add 1 (c96 h st) (add 2 (c302 h st) (add 25 (c322 h st hn) (add 9 (c312 h st) (add 19 (c325 h st hn) (add 10 (c326 h st) (add 11 (c328 h st hn) (add 13 (c2 h) (add 12 (c1 h) (add 0 (c62 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c330 : Cut (flags t) 2199023255552 527376 := propagate (add 26 (c329 h st hn) (add 27 (c64 h) (add 33 (c39 h) (add 3 (c75 h st) (add 1 (c96 h st) (add 2 (c302 h st) (add 34 (c319 h st hn) (add 5 (c295 h st) (add 18 (c26 h) (add 25 (c27 h) (add 12 (c146 h) (add 17 (c54 h) (add 20 (c296 h st) (add 9 (c116 h st) (add 13 (c62 h) (add 0 (c2 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c331 : Cut (flags t) 2199056812032 8589934592 := propagate (add 18 (c320 h st hn) (add 0 (c31 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c332 : Cut (flags t) 2199023255552 525328 := propagate (add 26 (c329 h st hn) (add 27 (c64 h) (add 33 (c39 h) (add 3 (c75 h st) (add 1 (c96 h st) (add 2 (c302 h st) (add 34 (c319 h st hn) (add 11 (c330 h st hn) (add 25 (c331 h st hn) (add 9 (c312 h st) (add 18 (c28 h) (add 17 (c305 h st) (add 12 (c306 h st) (add 20 (c123 h) (add 0 (c115 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c333 : Cut (flags t) 67109888 8589934608 := propagate (add 3 (c75 h st) (add 1 (c96 h st) (add 2 (c302 h st) (add 11 (c76 h st) (add 17 (c84 h st) (add 18 (c77 h st) (add 0 (c79 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c334 : Cut (flags t) 2199023255552 16 := propagate (add 5 (c295 h st) (add 3 (c75 h st) (add 2 (c302 h st) (add 1 (c96 h st) (add 26 (c329 h st hn) (add 33 (c39 h) (add 10 (c333 h st) (add 19 (c332 h st hn) (add 12 (c38 h) (add 9 (c301 h st) (add 17 (c298 h) (add 25 (c321 h st hn) (add 11 (c1 h) (add 0 (c101 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c335 : Cut (flags t) 2199023781888 1024 := propagate (add 12 (c38 h) (add 20 (c63 h) (add 4 (c334 h st hn) (add 3 (c122 h) (add 1 (c96 h st) (add 25 (c127 h) (add 34 (c319 h st hn) (add 5 (c295 h st) (add 6 (c282 h) (add 33 (c133 h) (add 26 (c39 h) (add 27 (c20 h) (add 17 (c17 h) (add 13 (c287 h) (add 9 (c3 h) (add 0 (c198 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c336 : Cut (flags t) 2199023780352 0 := propagate (add 4 (c334 h st hn) (add 3 (c122 h) (add 1 (c96 h st) (add 25 (c127 h) (add 5 (c295 h st) (add 2 (c301 h st) (add 0 (c98 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c337 : Cut (flags t) 2199023779840 1024 := propagate (add 9 (c336 h st hn) (add 12 (c38 h) (add 4 (c334 h st hn) (add 3 (c122 h) (add 1 (c96 h st) (add 11 (c335 h st hn) (add 0 (c1 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c338 : Cut (flags t) 2199023910916 2048 := propagate (add 4 (c334 h st hn) (add 25 (c127 h) (add 34 (c319 h st hn) (add 18 (c132 h) (add 33 (c29 h) (add 26 (c39 h) (add 3 (c122 h) (add 1 (c96 h st) (add 9 (c336 h st hn) (add 12 (c38 h) (add 13 (c4 h) (add 10 (c337 h st hn) (add 20 (c63 h) (add 5 (c295 h st) (add 6 (c282 h) (add 27 (c211 h) (add 0 (c280 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c339 : Cut (flags t) 2199023779844 2048 := propagate (add 4 (c334 h st hn) (add 3 (c122 h) (add 1 (c96 h st) (add 9 (c336 h st hn) (add 12 (c38 h) (add 13 (c4 h) (add 10 (c337 h st hn) (add 20 (c63 h) (add 25 (c127 h) (add 34 (c319 h st hn) (add 18 (c132 h) (add 33 (c29 h) (add 26 (c39 h) (add 17 (c338 h st hn) (add 27 (c21 h) (add 0 (c208 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c340 : Cut (flags t) 2199023779840 2048 := propagate (add 10 (c337 h st hn) (add 9 (c336 h st hn) (add 12 (c38 h) (add 20 (c63 h) (add 4 (c334 h st hn) (add 3 (c122 h) (add 1 (c96 h st) (add 25 (c127 h) (add 34 (c319 h st hn) (add 5 (c295 h st) (add 6 (c282 h) (add 13 (c4 h) (add 2 (c339 h st hn) (add 17 (c84 h st) (add 26 (c298 h) (add 27 (c211 h) (add 18 (c123 h) (add 33 (c29 h) (add 0 (c279 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c341 : Cut (flags t) 2199023779840 0 := propagate (add 4 (c334 h st hn) (add 3 (c122 h) (add 1 (c96 h st) (add 25 (c127 h) (add 5 (c295 h st) (add 6 (c282 h) (add 20 (c63 h) (add 12 (c38 h) (add 10 (c337 h st hn) (add 11 (c340 h st hn) (add 33 (c133 h) (add 18 (c30 h) (add 26 (c39 h) (add 2 (c85 h st) (add 17 (c100 h st) (add 27 (c209 h) (add 13 (c255 h) (add 0 (c105 h st) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c342 : Cut (flags t) 2199023258624 0 := propagate (add 19 (c341 h st hn) (add 4 (c334 h st hn) (add 3 (c122 h) (add 1 (c96 h st) (add 25 (c127 h) (add 5 (c295 h st) (add 18 (c30 h) (add 2 (c85 h st) (add 33 (c311 h st) (add 17 (c100 h st) (add 26 (c39 h) (add 0 (c162 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c343 : Cut (flags t) 2199023255556 2048 := propagate (add 19 (c341 h st hn) (add 4 (c334 h st hn) (add 3 (c122 h) (add 1 (c96 h st) (add 25 (c127 h) (add 5 (c295 h st) (add 33 (c311 h st) (add 18 (c132 h) (add 9 (c98 h st) (add 26 (c39 h) (add 20 (c283 h) (add 17 (c162 h) (add 12 (c103 h st) (add 13 (c44 h) (add 0 (c4 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c344 : Cut (flags t) 2207613191168 0 := propagate (add 4 (c334 h st hn) (add 3 (c122 h) (add 1 (c96 h st) (add 11 (c342 h st hn) (add 2 (c343 h st hn) (add 17 (c84 h st) (add 9 (c48 h) (add 19 (c341 h st hn) (add 25 (c127 h) (add 34 (c319 h st hn) (add 5 (c295 h st) (add 6 (c282 h) (add 26 (c39 h) (add 12 (c161 h) (add 13 (c62 h) (add 18 (c88 h st) (add 27 (c284 h) (add 20 (c123 h) (add 0 (c281 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c345 : Cut (flags t) 2199023256576 0 := propagate (add 19 (c341 h st hn) (add 4 (c334 h st hn) (add 25 (c127 h) (add 34 (c319 h st hn) (add 5 (c295 h st) (add 11 (c342 h st hn) (add 33 (c344 h st hn) (add 18 (c29 h) (add 0 (c242 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c346 : Cut (flags t) 2199023255552 8589936640 := propagate (add 19 (c341 h st hn) (add 4 (c334 h st hn) (add 25 (c127 h) (add 34 (c319 h st hn) (add 5 (c295 h st) (add 18 (c29 h) (add 0 (c242 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c347 : Cut (flags t) 2199023255552 2048 := propagate (add 10 (c345 h st hn) (add 19 (c341 h st hn) (add 4 (c334 h st hn) (add 3 (c122 h) (add 1 (c96 h st) (add 25 (c127 h) (add 33 (c346 h st hn) (add 26 (c39 h) (add 27 (c20 h) (add 17 (c17 h) (add 20 (c288 h) (add 18 (c283 h) (add 9 (c16 h) (add 12 (c1 h) (add 13 (c2 h) (add 0 (c62 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c348 : Cut (flags t) 2207613190144 0 := propagate (add 4 (c334 h st hn) (add 11 (c347 h st hn) (add 18 (c30 h) (add 10 (c345 h st hn) (add 19 (c341 h st hn) (add 25 (c127 h) (add 3 (c122 h) (add 26 (c39 h) (add 20 (c283 h) (add 27 (c20 h) (add 17 (c17 h) (add 0 (c288 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c349 : Cut (flags t) 2199023255552 0 := propagate (add 5 (c295 h st) (add 34 (c319 h st hn) (add 4 (c334 h st hn) (add 3 (c122 h) (add 1 (c96 h st) (add 19 (c341 h st hn) (add 11 (c347 h st hn) (add 18 (c30 h) (add 33 (c348 h st hn) (add 12 (c133 h) (add 2 (c311 h st) (add 20 (c277 h) (add 9 (c137 h) (add 0 (c10 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c350 : Cut (flags t) 131072 8691385352 := propagate (add 41 (c349 h st hn) (add 1 (c96 h st) (add 27 (c20 h) (add 5 (c36 h) (add 12 (c37 h) (add 6 (c66 h st) (add 13 (c67 h st) (add 9 (c6 h) (add 20 (c149 h) (add 2 (c10 h) (add 4 (c302 h st) (add 11 (c102 h st) (add 34 (c251 h) (add 0 (c29 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c351 : Cut (flags t) 201326592 72 := propagate (add 5 (c66 h st) (add 0 (c157 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c352 : Cut (flags t) 0 8591769634 := propagate (add 41 (c349 h st hn) (add 2 (c311 h st) (add 12 (c34 h) (add 9 (c10 h) (add 0 (c137 h) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c353 : Cut (flags t) 201330784 0 := propagate (add 13 (c67 h st) (add 0 (c59 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c354 : Cut (flags t) 201457744 8625325058 := propagate (add 5 (c352 h st hn) (add 12 (c353 h st) (add 34 (c251 h) (add 11 (c29 h) (add 9 (c131 h) (add 2 (c10 h) (add 13 (c3 h) (add 0 (c151 h) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c355 : Cut (flags t) 0 35389456 := propagate (add 2 (c302 h st) (add 9 (c312 h st) (add 0 (c10 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c356 : Cut (flags t) 131072 8625329672 := propagate (add 41 (c349 h st hn) (add 2 (c10 h) (add 1 (c96 h st) (add 26 (c350 h st hn) (add 4 (c355 h st) (add 5 (c352 h st hn) (add 6 (c66 h st) (add 27 (c354 h st hn) (add 13 (c73 h st) (add 11 (c1 h) (add 34 (c248 h) (add 0 (c130 hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c357 : Cut (flags t) 67112992 135790592 := propagate (add 6 (c66 h st) (add 13 (c67 h st) (add 0 (c72 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c358 : Cut (flags t) 131072 8625325064 := propagate (add 26 (c350 h st hn) (add 1 (c96 h st) (add 5 (c352 h st hn) (add 4 (c355 h st) (add 6 (c66 h st) (add 27 (c354 h st hn) (add 12 (c357 h st) (add 13 (c73 h st) (add 9 (c356 h st hn) (add 34 (c248 h) (add 11 (c131 h) (add 0 (c199 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h in
private theorem c359 : Cut (flags t) 512 8590472194 := propagate (add 11 (c131 h) (add 0 (c5 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c360 : Cut (flags t) 1180224 8590459906 := propagate (add 2 (c13 h) (add 13 (c49 h) (add 12 (c359 h) (add 5 (c137 h) (add 0 (c67 h st) (nil (flags t))))))) (by decide +kernel)
include h in
private theorem c361 : Cut (flags t) 8256 8757971976 := propagate (add 4 (c24 h) (add 34 (c29 h) (add 0 (c248 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c362 : Cut (flags t) 68302960 8758494734 := propagate (add 41 (c349 h st hn) (add 34 (c141 hn) (add 0 (c248 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c363 : Cut (flags t) 135264 8624276488 := propagate (add 1 (c96 h st) (add 20 (c358 h st hn) (add 9 (c360 h st) (add 26 (c350 h st hn) (add 27 (c160 h) (add 13 (c67 h st) (add 2 (c246 h) (add 11 (c361 h) (add 4 (c92 h st) (add 0 (c362 h st hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c364 : Cut (flags t) 131168 8624276488 := propagate (add 41 (c349 h st hn) (add 1 (c96 h st) (add 20 (c358 h st hn) (add 9 (c360 h st) (add 26 (c350 h st hn) (add 27 (c160 h) (add 12 (c363 h st hn) (add 13 (c3 h) (add 11 (c1 h) (add 2 (c246 h) (add 4 (c95 h st) (add 34 (c248 h) (add 0 (c138 hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c365 : Cut (flags t) 1060928 8623752232 := propagate (add 41 (c349 h st hn) (add 2 (c246 h) (add 1 (c96 h st) (add 19 (c125 h) (add 17 (c87 h st) (add 27 (c149 h) (add 26 (c36 h) (add 9 (c6 h) (add 11 (c361 h) (add 4 (c92 h st) (add 34 (c248 h) (add 0 (c140 hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c366 : Cut (flags t) 1060928 8590197800 := propagate (add 1 (c96 h st) (add 2 (c246 h) (add 19 (c125 h) (add 17 (c87 h st) (add 25 (c365 h st hn) (add 4 (c127 h) (add 11 (c78 h st) (add 0 (c92 h st) (nil (flags t)))))))))) (by decide +kernel)
include h in
private theorem c367 : Cut (flags t) 34877440 8589934592 := propagate (add 11 (c31 h) (add 34 (c250 h) (add 0 (c144 h) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c368 : Cut (flags t) 68431936 8589937688 := propagate (add 25 (c367 h) (add 34 (c144 h) (add 17 (c80 h st) (add 27 (c43 h) (add 0 (c18 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c369 : Cut (flags t) 1060928 8589935656 := propagate (add 41 (c349 h st hn) (add 1 (c96 h st) (add 2 (c246 h) (add 19 (c125 h) (add 26 (c36 h) (add 18 (c366 h st hn) (add 4 (c242 h) (add 25 (c367 h) (add 11 (c368 h st) (add 17 (c101 h st) (add 34 (c57 h) (add 0 (c117 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c370 : Cut (flags t) 1316864 8623489032 := propagate (add 1 (c96 h st) (add 4 (c30 h) (add 2 (c302 h st) (add 26 (c104 h st) (add 17 (c101 h st) (add 27 (c160 h) (add 34 (c249 h) (add 0 (c115 h st) (nil (flags t)))))))))) (by decide +kernel)
include h in
private theorem c371 : Cut (flags t) 266752 34 := propagate (add 2 (c14 h) (add 0 (c137 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c372 : Cut (flags t) 1314816 8589943848 := propagate (add 1 (c96 h st) (add 9 (c371 h) (add 11 (c2 h) (add 25 (c31 h) (add 0 (c370 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c373 : Cut (flags t) 1054720 8623760940 := propagate (add 41 (c349 h st hn) (add 6 (c68 h st) (add 1 (c96 h st) (add 19 (c125 h) (add 17 (c87 h st) (add 26 (c36 h) (add 4 (c92 h st) (add 27 (c160 h) (add 34 (c244 h) (add 0 (c136 hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c374 : Cut (flags t) 1054720 8623760936 := propagate (add 1 (c96 h st) (add 2 (c373 h st hn) (add 19 (c311 h st) (add 4 (c302 h st) (add 17 (c100 h st) (add 26 (c102 h st) (add 0 (c145 h) (nil (flags t))))))))) (by decide +kernel)
include h st in
private theorem c375 : Cut (flags t) 6144 262200 := propagate (add 1 (c96 h st) (add 2 (c302 h st) (add 19 (c92 h st) (add 0 (c125 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c376 : Cut (flags t) 6144 8590206504 := propagate (add 41 (c349 h st hn) (add 6 (c68 h st) (add 4 (c375 h st) (add 25 (c127 h) (add 1 (c96 h st) (add 34 (c244 h) (add 20 (c374 h st hn) (add 19 (c352 h st hn) (add 27 (c42 h) (add 2 (c125 h) (add 17 (c100 h st) (add 26 (c102 h st) (add 0 (c156 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c377 : Cut (flags t) 6144 271912 := propagate (add 4 (c375 h st) (add 25 (c127 h) (add 1 (c96 h st) (add 33 (c376 h st hn) (add 26 (c187 h) (add 27 (c20 h) (add 17 (c17 h) (add 2 (c102 h st) (add 20 (c220 h) (add 19 (c125 h) (add 0 (c10 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c378 : Cut (flags t) 4624 40 := propagate (add 25 (c127 h) (add 1 (c96 h st) (add 2 (c98 h st) (add 0 (c137 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c379 : Cut (flags t) 6144 262188 := propagate (add 4 (c375 h st) (add 9 (c378 h st) (add 25 (c127 h) (add 1 (c96 h st) (add 10 (c85 h st) (add 19 (c125 h) (add 17 (c87 h st) (add 13 (c377 h st hn) (add 20 (c10 h) (add 27 (c149 h) (add 6 (c139 h) (add 33 (c369 h st hn) (add 26 (c20 h) (add 0 (c187 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c380 : Cut (flags t) 6144 262184 := propagate (add 1 (c96 h st) (add 4 (c375 h st) (add 25 (c127 h) (add 9 (c378 h st) (add 2 (c379 h st hn) (add 17 (c100 h st) (add 26 (c102 h st) (add 10 (c142 h) (add 33 (c187 h) (add 13 (c377 h st hn) (add 19 (c311 h st) (add 0 (c113 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c381 : Cut (flags t) 6180 33554440 := propagate (add 6 (c66 h st) (add 13 (c67 h st) (add 1 (c96 h st) (add 4 (c302 h st) (add 17 (c100 h st) (add 26 (c102 h st) (add 27 (c107 h st) (add 0 (c151 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c382 : Cut (flags t) 67115008 33816584 := propagate (add 1 (c96 h st) (add 5 (c380 h st hn) (add 2 (c381 h st) (add 17 (c86 h st) (add 10 (c85 h st) (add 6 (c66 h st) (add 13 (c67 h st) (add 33 (c187 h) (add 27 (c353 h st) (add 19 (c364 h st hn) (add 4 (c108 h st) (add 34 (c248 h) (add 20 (c129 h) (add 0 (c69 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c383 : Cut (flags t) 6144 33816584 := propagate (add 5 (c380 h st hn) (add 6 (c66 h st) (add 13 (c67 h st) (add 1 (c96 h st) (add 2 (c381 h st) (add 10 (c85 h st) (add 17 (c86 h st) (add 26 (c382 h st hn) (add 27 (c20 h) (add 4 (c104 h st) (add 33 (c217 h) (add 20 (c149 h) (add 19 (c350 h st hn) (add 0 (c69 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c384 : Cut (flags t) 6144 262152 := propagate (add 1 (c96 h st) (add 5 (c380 h st hn) (add 6 (c66 h st) (add 13 (c67 h st) (add 25 (c383 h st hn) (add 4 (c127 h) (add 2 (c302 h st) (add 19 (c92 h st) (add 20 (c93 h st) (add 0 (c58 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c385 : Cut (flags t) 33558560 262152 := propagate (add 6 (c66 h st) (add 13 (c67 h st) (add 9 (c6 h) (add 11 (c384 h st hn) (add 4 (c127 h) (add 10 (c316 h st) (add 2 (c302 h st) (add 17 (c78 h st) (add 19 (c7 h) (add 20 (c8 h) (add 0 (c58 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c386 : Cut (flags t) 4128 33818640 := propagate (add 6 (c66 h st) (add 13 (c67 h st) (add 34 (c25 h) (add 33 (c24 h) (add 0 (c60 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c387 : Cut (flags t) 8589938720 262156 := propagate (add 11 (c384 h st hn) (add 25 (c385 h st hn) (add 4 (c386 h st) (add 6 (c66 h st) (add 13 (c67 h st) (add 1 (c96 h st) (add 26 (c193 h) (add 34 (c60 h) (add 10 (c200 h) (add 20 (c170 h) (add 0 (c90 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c388 : Cut (flags t) 4128 262156 := propagate (add 11 (c384 h st hn) (add 25 (c385 h st hn) (add 4 (c386 h st) (add 6 (c66 h st) (add 13 (c67 h st) (add 1 (c96 h st) (add 33 (c387 h st hn) (add 34 (c29 h) (add 19 (c235 h) (add 27 (c251 h) (add 10 (c88 h st) (add 0 (c361 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c389 : Cut (flags t) 4128 8590196744 := propagate (add 6 (c66 h st) (add 13 (c67 h st) (add 9 (c6 h) (add 2 (c388 h st hn) (add 20 (c246 h) (add 19 (c69 h st) (add 17 (c12 h) (add 11 (c384 h st hn) (add 25 (c385 h st hn) (add 4 (c386 h st) (add 34 (c29 h) (add 10 (c358 h st hn) (add 0 (c234 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c390 : Cut (flags t) 4128 262152 := propagate (add 11 (c384 h st hn) (add 6 (c66 h st) (add 13 (c67 h st) (add 9 (c6 h) (add 25 (c385 h st hn) (add 4 (c386 h st) (add 2 (c388 h st hn) (add 20 (c246 h) (add 19 (c69 h st) (add 17 (c12 h) (add 33 (c389 h st hn) (add 26 (c193 h) (add 34 (c60 h) (add 27 (c74 h st) (add 10 (c200 h) (add 0 (c211 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c391 : Cut (flags t) 8589947924 33554472 := propagate (add 1 (c96 h st) (add 6 (c139 h) (add 26 (c184 h) (add 17 (c103 h st) (add 19 (c166 h) (add 0 (c162 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c392 : Cut (flags t) 8657186900 17215262250 := propagate (add 41 (c349 h st hn) (add 27 (c181 hn) (add 0 (c229 hn) (nil (flags t))))) (by decide +kernel)
include h in
private theorem c393 : Cut (flags t) 17179877456 33555464 := propagate (add 27 (c251 h) (add 0 (c248 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c394 : Cut (flags t) 8589946900 34340872 := propagate (add 1 (c96 h st) (add 5 (c390 h st hn) (add 6 (c139 h) (add 10 (c391 h st) (add 34 (c393 h) (add 20 (c246 h) (add 9 (c6 h) (add 11 (c384 h st hn) (add 17 (c12 h) (add 26 (c162 h) (add 0 (c392 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c395 : Cut (flags t) 8590077972 33816584 := propagate (add 41 (c349 h st hn) (add 19 (c394 h st hn) (add 1 (c96 h st) (add 5 (c390 h st hn) (add 6 (c139 h) (add 10 (c391 h st) (add 34 (c393 h) (add 20 (c246 h) (add 9 (c6 h) (add 11 (c384 h st hn) (add 26 (c183 h) (add 27 (c20 h) (add 0 (c218 hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c396 : Cut (flags t) 8589946900 33816584 := propagate (add 41 (c349 h st hn) (add 9 (c6 h) (add 1 (c96 h st) (add 5 (c390 h st hn) (add 6 (c139 h) (add 11 (c384 h st hn) (add 20 (c246 h) (add 10 (c391 h st) (add 34 (c393 h) (add 19 (c394 h st hn) (add 17 (c395 h st hn) (add 26 (c17 h) (add 27 (c18 h) (add 0 (c232 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c397 : Cut (flags t) 12304 33816588 := propagate (add 9 (c6 h) (add 1 (c96 h st) (add 5 (c390 h st hn) (add 6 (c139 h) (add 11 (c384 h st hn) (add 19 (c125 h) (add 20 (c10 h) (add 10 (c88 h st) (add 34 (c170 h) (add 0 (c393 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c398 : Cut (flags t) 12304 33816584 := propagate (add 41 (c349 h st hn) (add 1 (c96 h st) (add 5 (c390 h st hn) (add 6 (c139 h) (add 11 (c384 h st hn) (add 2 (c397 h st hn) (add 33 (c396 h st hn) (add 34 (c244 h) (add 0 (c29 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c399 : Cut (flags t) 4096 262168 := propagate (add 5 (c390 h st hn) (add 11 (c384 h st hn) (add 1 (c96 h st) (add 2 (c302 h st) (add 10 (c76 h st) (add 19 (c125 h) (add 17 (c78 h st) (add 0 (c87 h st) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c400 : Cut (flags t) 5120 262182 := propagate (add 19 (c125 h) (add 0 (c88 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c401 : Cut (flags t) 4096 34340872 := propagate (add 1 (c96 h st) (add 5 (c390 h st hn) (add 4 (c399 h st hn) (add 9 (c378 h st) (add 11 (c384 h st hn) (add 13 (c398 h st hn) (add 10 (c2 h) (add 2 (c400 h st) (add 33 (c311 h st) (add 26 (c184 h) (add 17 (c103 h st) (add 0 (c162 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c402 : Cut (flags t) 4096 33816584 := propagate (add 5 (c390 h st hn) (add 4 (c399 h st hn) (add 9 (c378 h st) (add 11 (c384 h st hn) (add 1 (c96 h st) (add 13 (c398 h st hn) (add 6 (c68 h st) (add 10 (c2 h) (add 2 (c400 h st) (add 19 (c401 h st hn) (add 33 (c235 h) (add 26 (c184 h) (add 17 (c103 h st) (add 27 (c210 h) (add 20 (c169 h) (add 0 (c255 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c403 : Cut (flags t) 4096 262152 := propagate (add 4 (c399 h st hn) (add 25 (c402 h st hn) (add 0 (c127 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c404 : Cut (flags t) 33558528 40 := propagate (add 41 (c349 h st hn) (add 4 (c127 h) (add 2 (c302 h st) (add 18 (c403 h st hn) (add 11 (c31 h) (add 10 (c316 h st) (add 1 (c96 h st) (add 9 (c371 h) (add 33 (c174 h) (add 6 (c0 h) (add 19 (c125 h) (add 13 (c2 h) (add 20 (c369 h st hn) (add 26 (c36 h) (add 0 (c296 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c405 : Cut (flags t) 34607104 8 := propagate (add 5 (c404 h st hn) (add 6 (c66 h st) (add 13 (c67 h st) (add 18 (c403 h st hn) (add 17 (c54 h) (add 4 (c127 h) (add 10 (c316 h st) (add 33 (c367 h) (add 26 (c55 h) (add 27 (c225 h) (add 0 (c19 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c406 : Cut (flags t) 33558528 8 := propagate (add 18 (c403 h st hn) (add 4 (c127 h) (add 17 (c54 h) (add 2 (c302 h st) (add 5 (c404 h st hn) (add 6 (c66 h st) (add 13 (c67 h st) (add 9 (c6 h) (add 20 (c405 h st hn) (add 19 (c69 h st) (add 0 (c9 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c407 : Cut (flags t) 8724557920 17282106910 := propagate (add 41 (c349 h st hn) (add 11 (c205 hn) (add 0 (c104 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c408 : Cut (flags t) 8589938720 1573916 := propagate (add 6 (c66 h st) (add 13 (c67 h st) (add 9 (c6 h) (add 17 (c9 h) (add 25 (c406 h st hn) (add 18 (c403 h st hn) (add 1 (c96 h st) (add 34 (c60 h) (add 27 (c123 h) (add 26 (c353 h st) (add 0 (c407 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c409 : Cut (flags t) 67112992 1572864 := propagate (add 6 (c66 h st) (add 27 (c353 h st) (add 0 (c357 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c410 : Cut (flags t) 4128 1572892 := propagate (add 18 (c403 h st hn) (add 6 (c66 h st) (add 13 (c67 h st) (add 9 (c6 h) (add 17 (c9 h) (add 26 (c409 h st) (add 33 (c252 h) (add 25 (c406 h st hn) (add 10 (c326 h st) (add 0 (c408 h st hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c411 : Cut (flags t) 4128 1572876 := propagate (add 6 (c66 h st) (add 13 (c67 h st) (add 9 (c6 h) (add 25 (c406 h st hn) (add 18 (c403 h st hn) (add 17 (c9 h) (add 26 (c409 h st) (add 33 (c252 h) (add 4 (c410 h st hn) (add 34 (c60 h) (add 10 (c200 h) (add 27 (c123 h) (add 0 (c206 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c412 : Cut (flags t) 8590987312 67108872 := propagate (add 25 (c406 h st hn) (add 18 (c403 h st hn) (add 6 (c66 h st) (add 13 (c67 h st) (add 2 (c246 h) (add 1 (c46 h) (add 10 (c200 h) (add 17 (c124 h) (add 0 (c84 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c413 : Cut (flags t) 8590987296 67633160 := propagate (add 6 (c66 h st) (add 13 (c67 h st) (add 25 (c406 h st hn) (add 4 (c412 h st hn) (add 10 (c326 h st) (add 27 (c20 h) (add 17 (c17 h) (add 0 (c149 h) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c414 : Cut (flags t) 8 0 := propagate (add 4 (c75 h st) (add 0 (c122 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c415 : Cut (flags t) 2 0 := propagate (add 3 (c414 h st) (add 0 (c96 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c416 : Cut (flags t) 8590987296 0 := propagate (add 3 (c414 h st) (add 6 (c66 h st) (add 13 (c67 h st) (add 19 (c58 h) (add 2 (c246 h) (add 25 (c406 h st hn) (add 18 (c403 h st hn) (add 26 (c413 h st hn) (add 27 (c353 h st) (add 17 (c197 h) (add 0 (c305 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c417 : Cut (flags t) 1052704 0 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 6 (c66 h st) (add 13 (c67 h st) (add 25 (c406 h st hn) (add 18 (c403 h st hn) (add 2 (c246 h) (add 33 (c416 h st hn) (add 11 (c370 h st) (add 34 (c144 h) (add 17 (c249 h) (add 27 (c43 h) (add 10 (c84 h st) (add 0 (c18 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c418 : Cut (flags t) 262148 0 := propagate (add 4 (c302 h st) (add 0 (c132 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c419 : Cut (flags t) 4128 0 := propagate (add 3 (c414 h st) (add 18 (c403 h st hn) (add 2 (c418 h st) (add 6 (c66 h st) (add 13 (c67 h st) (add 20 (c417 h st hn) (add 19 (c69 h st) (add 0 (c411 h st hn) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c420 : Cut (flags t) 12304 135266304 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 5 (c419 h st hn) (add 18 (c403 h st hn) (add 2 (c418 h st) (add 19 (c125 h) (add 33 (c242 h) (add 6 (c139 h) (add 9 (c371 h) (add 17 (c9 h) (add 25 (c406 h st hn) (add 34 (c123 h) (add 10 (c248 h) (add 0 (c256 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c421 : Cut (flags t) 12304 1048576 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 41 (c349 h st hn) (add 5 (c419 h st hn) (add 6 (c139 h) (add 18 (c403 h st hn) (add 9 (c371 h) (add 2 (c418 h st) (add 19 (c125 h) (add 17 (c9 h) (add 25 (c406 h st hn) (add 33 (c242 h) (add 11 (c30 h) (add 27 (c420 h st hn) (add 10 (c211 h) (add 34 (c251 h) (add 26 (c231 h) (add 0 (c204 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c422 : Cut (flags t) 8724557888 102239796 := propagate (add 41 (c349 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 34 (c275 hn) (add 0 (c203 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c423 : Cut (flags t) 8589946880 1048576 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 4 (c421 h st hn) (add 5 (c419 h st hn) (add 6 (c139 h) (add 18 (c403 h st hn) (add 9 (c371 h) (add 2 (c418 h st) (add 19 (c125 h) (add 17 (c9 h) (add 25 (c406 h st hn) (add 26 (c190 h) (add 10 (c326 h st) (add 11 (c104 h st) (add 27 (c20 h) (add 0 (c422 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c424 : Cut (flags t) 12288 1048576 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 41 (c349 h st hn) (add 18 (c403 h st hn) (add 5 (c419 h st hn) (add 9 (c371 h) (add 2 (c418 h st) (add 19 (c125 h) (add 17 (c9 h) (add 25 (c406 h st hn) (add 6 (c139 h) (add 4 (c421 h st hn) (add 33 (c423 h st hn) (add 26 (c36 h) (add 10 (c142 h) (add 11 (c80 h st) (add 27 (c108 h st) (add 34 (c254 h) (add 0 (c155 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c425 : Cut (flags t) 17247377472 8625071668 := propagate (add 41 (c349 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 27 (c253 hn) (add 0 (c240 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c426 : Cut (flags t) 4096 8590983184 := propagate (add 3 (c414 h st) (add 41 (c349 h st hn) (add 1 (c415 h st) (add 5 (c419 h st hn) (add 13 (c424 h st hn) (add 6 (c68 h st) (add 18 (c403 h st hn) (add 9 (c371 h) (add 2 (c418 h st) (add 19 (c125 h) (add 17 (c9 h) (add 25 (c406 h st hn) (add 26 (c36 h) (add 10 (c142 h) (add 11 (c2 h) (add 34 (c153 h) (add 0 (c425 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c427 : Cut (flags t) 4096 1048592 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 13 (c424 h st hn) (add 18 (c403 h st hn) (add 2 (c418 h st) (add 5 (c419 h st hn) (add 19 (c125 h) (add 9 (c371 h) (add 25 (c406 h st hn) (add 33 (c426 h st hn) (add 26 (c190 h) (add 10 (c326 h st) (add 11 (c104 h st) (add 0 (c2 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c428 : Cut (flags t) 8724550736 102246948 := propagate (add 41 (c349 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 34 (c201 hn) (add 0 (c251 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c429 : Cut (flags t) 4096 1048576 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 18 (c403 h st hn) (add 2 (c418 h st) (add 5 (c419 h st hn) (add 19 (c125 h) (add 9 (c371 h) (add 25 (c406 h st hn) (add 17 (c9 h) (add 13 (c424 h st hn) (add 6 (c68 h st) (add 4 (c427 h st hn) (add 33 (c242 h) (add 11 (c30 h) (add 10 (c2 h) (add 26 (c142 h) (add 27 (c255 h) (add 0 (c428 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c430 : Cut (flags t) 4112 8192 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 41 (c349 h st hn) (add 5 (c419 h st hn) (add 6 (c68 h st) (add 20 (c429 h st hn) (add 18 (c403 h st hn) (add 2 (c418 h st) (add 19 (c125 h) (add 9 (c371 h) (add 25 (c406 h st hn) (add 33 (c242 h) (add 34 (c56 h) (add 11 (c30 h) (add 10 (c2 h) (add 17 (c84 h st) (add 26 (c142 h) (add 27 (c221 h) (add 0 (c167 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c431 : Cut (flags t) 4096 67117056 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 4 (c430 h st hn) (add 18 (c403 h st hn) (add 2 (c418 h st) (add 5 (c419 h st hn) (add 19 (c125 h) (add 9 (c371 h) (add 25 (c406 h st hn) (add 10 (c326 h st) (add 11 (c104 h st) (add 0 (c2 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c432 : Cut (flags t) 4096 8192 := propagate (add 3 (c414 h st) (add 20 (c429 h st hn) (add 5 (c419 h st hn) (add 18 (c403 h st hn) (add 4 (c430 h st hn) (add 26 (c431 h st hn) (add 33 (c190 h) (add 10 (c333 h st) (add 0 (c372 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c433 : Cut (flags t) 4096 8589934608 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 5 (c419 h st hn) (add 13 (c432 h st hn) (add 6 (c139 h) (add 20 (c429 h st hn) (add 25 (c406 h st hn) (add 18 (c403 h st hn) (add 10 (c369 h st hn) (add 11 (c370 h st) (add 0 (c76 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c434 : Cut (flags t) 4096 16 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 13 (c432 h st hn) (add 20 (c429 h st hn) (add 18 (c403 h st hn) (add 2 (c418 h st) (add 5 (c419 h st hn) (add 19 (c125 h) (add 25 (c406 h st hn) (add 33 (c433 h st hn) (add 26 (c190 h) (add 10 (c326 h st) (add 27 (c20 h) (add 17 (c17 h) (add 0 (c149 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c435 : Cut (flags t) 4096 67109888 := propagate (add 3 (c414 h st) (add 13 (c432 h st hn) (add 20 (c429 h st hn) (add 25 (c406 h st hn) (add 27 (c20 h) (add 17 (c17 h) (add 0 (c149 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c436 : Cut (flags t) 4096 1024 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 41 (c349 h st hn) (add 18 (c403 h st hn) (add 4 (c434 h st hn) (add 11 (c30 h) (add 20 (c429 h st hn) (add 5 (c419 h st hn) (add 13 (c432 h st hn) (add 6 (c139 h) (add 34 (c56 h) (add 2 (c418 h st) (add 19 (c125 h) (add 33 (c242 h) (add 9 (c371 h) (add 25 (c406 h st hn) (add 26 (c435 h st hn) (add 27 (c233 h) (add 17 (c305 h st) (add 0 (c196 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c437 : Cut (flags t) 4096 0 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 18 (c403 h st hn) (add 2 (c418 h st) (add 5 (c419 h st hn) (add 19 (c125 h) (add 20 (c429 h st hn) (add 13 (c432 h st hn) (add 6 (c139 h) (add 4 (c434 h st hn) (add 33 (c242 h) (add 10 (c436 h st hn) (add 17 (c168 h) (add 0 (c84 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c438 : Cut (flags t) 8658101248 33685504 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 2 (c84 h st) (add 4 (c302 h st) (add 11 (c100 h st) (add 18 (c418 h st) (add 34 (c170 h) (add 6 (c246 h) (add 5 (c66 h st) (add 27 (c157 h) (add 9 (c49 h) (add 19 (c268 h) (add 0 (c274 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c439 : Cut (flags t) 68166656 33685504 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 2 (c84 h st) (add 4 (c302 h st) (add 11 (c100 h st) (add 6 (c246 h) (add 5 (c66 h st) (add 27 (c157 h) (add 33 (c438 h st hn) (add 19 (c311 h st) (add 0 (c121 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c440 : Cut (flags t) 68166672 8623489024 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 17 (c439 h st hn) (add 27 (c149 h) (add 19 (c245 h) (add 9 (c49 h) (add 5 (c34 h) (add 6 (c66 h st) (add 2 (c246 h) (add 18 (c143 h) (add 11 (c85 h st) (add 34 (c170 h) (add 0 (c247 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h in
private theorem c441 : Cut (flags t) 8658232400 2048 := propagate (add 18 (c194 h) (add 34 (c273 h) (add 0 (c170 h) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c442 : Cut (flags t) 8658232336 2048 := propagate (add 1 (c415 h st) (add 6 (c441 h) (add 2 (c188 h) (add 18 (c15 h) (add 34 (c272 h) (add 0 (c170 h) (nil (flags t)))))))) (by decide +kernel)
include h st in
private theorem c443 : Cut (flags t) 8658232336 0 := propagate (add 1 (c415 h st) (add 11 (c442 h st) (add 18 (c30 h) (add 2 (c85 h st) (add 0 (c271 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c444 : Cut (flags t) 68166672 33554432 := propagate (add 17 (c439 h st hn) (add 33 (c440 h st hn) (add 0 (c443 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c445 : Cut (flags t) 68166656 33554432 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 17 (c439 h st hn) (add 4 (c444 h st hn) (add 2 (c302 h st) (add 11 (c76 h st) (add 18 (c85 h st) (add 0 (c47 h) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c446 : Cut (flags t) 9216 234881040 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 2 (c302 h st) (add 11 (c76 h st) (add 0 (c106 h st) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c447 : Cut (flags t) 11264 234881024 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 4 (c446 h st) (add 18 (c30 h) (add 2 (c105 h st) (add 0 (c85 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c448 : Cut (flags t) 17179869264 234881024 := propagate (add 41 (c349 h st hn) (add 12 (c437 h st hn) (add 3 (c414 h st) (add 5 (c237 h) (add 33 (c261 h) (add 0 (c35 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c449 : Cut (flags t) 1188928 33554432 := propagate (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 26 (c445 h st hn) (add 27 (c149 h) (add 11 (c447 h st) (add 4 (c446 h st) (add 19 (c161 h) (add 34 (c448 h st hn) (add 18 (c170 h) (add 33 (c171 h) (add 5 (c126 h) (add 0 (c35 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c450 : Cut (flags t) 1188864 33554432 := propagate (add 1 (c415 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 26 (c445 h st hn) (add 27 (c149 h) (add 19 (c161 h) (add 4 (c446 h st) (add 11 (c447 h st) (add 6 (c449 h st hn) (add 5 (c66 h st) (add 2 (c188 h) (add 33 (c35 h) (add 18 (c15 h) (add 34 (c260 h) (add 0 (c170 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c451 : Cut (flags t) 1057792 33554432 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 26 (c445 h st hn) (add 17 (c450 h st hn) (add 2 (c84 h st) (add 27 (c21 h) (add 4 (c302 h st) (add 11 (c100 h st) (add 18 (c418 h st) (add 34 (c276 h) (add 0 (c170 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c452 : Cut (flags t) 33555456 0 := propagate (add 4 (c127 h) (add 0 (c316 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c453 : Cut (flags t) 9216 16 := propagate (add 12 (c437 h st hn) (add 3 (c414 h st) (add 1 (c415 h st) (add 25 (c452 h st) (add 20 (c451 h st hn) (add 2 (c302 h st) (add 9 (c312 h st) (add 11 (c76 h st) (add 17 (c84 h st) (add 18 (c85 h st) (add 19 (c89 h st) (add 27 (c211 h) (add 33 (c219 h) (add 26 (c298 h) (add 0 (c109 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c454 : Cut (flags t) 917520 235929600 := propagate (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 33 (c219 h) (add 34 (c123 h) (add 5 (c35 h) (add 6 (c448 h st hn) (add 0 (c66 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c455 : Cut (flags t) 16 8691910660 := propagate (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 5 (c35 h) (add 34 (c29 h) (add 6 (c66 h st) (add 0 (c236 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c456 : Cut (flags t) 17180009472 67108868 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 25 (c452 h st) (add 20 (c451 h st hn) (add 4 (c453 h st hn) (add 27 (c211 h) (add 11 (c447 h st) (add 19 (c161 h) (add 18 (c454 h st hn) (add 33 (c455 h st hn) (add 9 (c48 h) (add 6 (c236 h) (add 5 (c66 h st) (add 0 (c257 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c457 : Cut (flags t) 8590599248 17416063492 := propagate (add 12 (c437 h st hn) (add 1 (c415 h st) (add 41 (c349 h st hn) (add 3 (c414 h st) (add 5 (c163 hn) (add 0 (c91 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c458 : Cut (flags t) 140288 67108868 := propagate (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 25 (c452 h st) (add 20 (c451 h st hn) (add 4 (c453 h st hn) (add 27 (c211 h) (add 19 (c161 h) (add 18 (c454 h st hn) (add 11 (c447 h st) (add 9 (c48 h) (add 33 (c455 h st hn) (add 34 (c456 h st hn) (add 6 (c41 h) (add 0 (c457 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c459 : Cut (flags t) 140288 67108864 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 4 (c453 h st hn) (add 25 (c452 h st) (add 20 (c451 h st hn) (add 9 (c48 h) (add 27 (c211 h) (add 19 (c161 h) (add 11 (c447 h st) (add 18 (c454 h st hn) (add 2 (c458 h st hn) (add 6 (c258 h) (add 34 (c448 h st hn) (add 33 (c29 h) (add 5 (c165 h) (add 0 (c164 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c460 : Cut (flags t) 9216 67108864 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 4 (c453 h st hn) (add 25 (c452 h st) (add 20 (c451 h st hn) (add 17 (c459 h st hn) (add 2 (c84 h st) (add 27 (c21 h) (add 9 (c98 h st) (add 0 (c208 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c461 : Cut (flags t) 8589943808 17180000256 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 26 (c460 h st hn) (add 4 (c453 h st hn) (add 5 (c193 h) (add 25 (c452 h st) (add 2 (c84 h st) (add 9 (c98 h st) (add 20 (c451 h st hn) (add 18 (c418 h st) (add 19 (c12 h) (add 27 (c208 h) (add 11 (c100 h st) (add 6 (c120 h st) (add 0 (c182 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c462 : Cut (flags t) 8589943808 131072 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 4 (c453 h st hn) (add 25 (c452 h st) (add 2 (c84 h st) (add 9 (c98 h st) (add 20 (c451 h st hn) (add 18 (c418 h st) (add 19 (c12 h) (add 27 (c208 h) (add 11 (c100 h st) (add 26 (c460 h st hn) (add 5 (c193 h) (add 34 (c461 h st hn) (add 6 (c303 h st) (add 0 (c266 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c463 : Cut (flags t) 9216 131072 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 26 (c460 h st hn) (add 4 (c453 h st hn) (add 25 (c452 h st) (add 20 (c451 h st hn) (add 2 (c84 h st) (add 9 (c98 h st) (add 11 (c100 h st) (add 18 (c418 h st) (add 27 (c208 h) (add 19 (c12 h) (add 33 (c462 h st hn) (add 34 (c29 h) (add 6 (c303 h st) (add 5 (c66 h st) (add 0 (c243 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c464 : Cut (flags t) 9220 8589934592 := propagate (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 17 (c463 h st hn) (add 4 (c453 h st hn) (add 26 (c460 h st hn) (add 25 (c452 h st) (add 20 (c451 h st hn) (add 27 (c211 h) (add 6 (c258 h) (add 11 (c180 h) (add 18 (c15 h) (add 19 (c245 h) (add 5 (c34 h) (add 34 (c29 h) (add 0 (c239 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c465 : Cut (flags t) 8657183828 169609760 := propagate (add 41 (c349 h st hn) (add 12 (c437 h st hn) (add 3 (c414 h st) (add 1 (c415 h st) (add 34 (c177 hn) (add 0 (c262 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c466 : Cut (flags t) 9220 0 := propagate (add 26 (c460 h st hn) (add 17 (c463 h st hn) (add 19 (c245 h) (add 27 (c211 h) (add 9 (c48 h) (add 4 (c453 h st hn) (add 25 (c452 h st) (add 20 (c451 h st hn) (add 18 (c15 h) (add 6 (c258 h) (add 11 (c180 h) (add 33 (c464 h st hn) (add 5 (c193 h) (add 0 (c465 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c467 : Cut (flags t) 25837315088 169347620 := propagate (add 41 (c349 h st hn) (add 12 (c437 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 6 (c264 hn) (add 0 (c265 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c468 : Cut (flags t) 8589943808 0 := propagate (add 1 (c415 h st) (add 17 (c463 h st hn) (add 27 (c211 h) (add 25 (c452 h st) (add 20 (c451 h st hn) (add 26 (c460 h st hn) (add 19 (c245 h) (add 9 (c48 h) (add 2 (c466 h st hn) (add 18 (c10 h) (add 34 (c123 h) (add 11 (c89 h st) (add 4 (c453 h st hn) (add 5 (c193 h) (add 0 (c467 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c469 : Cut (flags t) 9216 33554432 := propagate (add 41 (c349 h st hn) (add 12 (c437 h st hn) (add 20 (c451 h st hn) (add 4 (c453 h st hn) (add 26 (c460 h st hn) (add 17 (c463 h st hn) (add 9 (c48 h) (add 27 (c211 h) (add 19 (c245 h) (add 2 (c466 h st hn) (add 18 (c10 h) (add 34 (c123 h) (add 33 (c468 h st hn) (add 5 (c34 h) (add 6 (c66 h st) (add 0 (c241 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c470 : Cut (flags t) 9216 0 := propagate (add 25 (c452 h st) (add 0 (c469 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c471 : Cut (flags t) 393232 1024 := propagate (add 1 (c415 h st) (add 12 (c437 h st hn) (add 11 (c30 h) (add 9 (c16 h) (add 0 (c1 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c472 : Cut (flags t) 131136 8624276480 := propagate (add 41 (c349 h st hn) (add 12 (c437 h st hn) (add 3 (c414 h st) (add 5 (c364 h st hn) (add 0 (c34 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c473 : Cut (flags t) 67248144 33554948 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 10 (c470 h st hn) (add 18 (c471 h st hn) (add 11 (c1 h) (add 19 (c298 h) (add 20 (c10 h) (add 27 (c149 h) (add 6 (c188 h) (add 34 (c248 h) (add 33 (c472 h st hn) (add 5 (c193 h) (add 0 (c191 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c474 : Cut (flags t) 8657185360 17215259684 := propagate (add 41 (c349 h st hn) (add 12 (c437 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 27 (c179 hn) (add 0 (c228 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c475 : Cut (flags t) 8657185296 17215259684 := propagate (add 3 (c414 h st) (add 41 (c349 h st hn) (add 6 (c474 h st hn) (add 27 (c41 h) (add 0 (c157 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c476 : Cut (flags t) 8657182736 33554436 := propagate (add 12 (c437 h st hn) (add 9 (c473 h st hn) (add 20 (c49 h) (add 10 (c470 h st hn) (add 18 (c471 h st hn) (add 11 (c176 h) (add 5 (c193 h) (add 19 (c183 h) (add 34 (c263 h) (add 0 (c475 h st hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c477 : Cut (flags t) 67248144 33554436 := propagate (add 3 (c414 h st) (add 10 (c470 h st hn) (add 18 (c471 h st hn) (add 9 (c473 h st hn) (add 20 (c49 h) (add 33 (c476 h st hn) (add 19 (c358 h st hn) (add 5 (c301 h st) (add 6 (c66 h st) (add 34 (c236 h) (add 11 (c135 h) (add 0 (c29 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c478 : Cut (flags t) 131072 8624276480 := propagate (add 41 (c349 h st hn) (add 12 (c437 h st hn) (add 6 (c472 h st hn) (add 5 (c34 h) (add 0 (c66 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c479 : Cut (flags t) 67248144 33554496 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 10 (c470 h st hn) (add 2 (c477 h st hn) (add 9 (c98 h st) (add 11 (c1 h) (add 18 (c471 h st hn) (add 19 (c298 h) (add 33 (c478 h st hn) (add 34 (c263 h) (add 5 (c193 h) (add 27 (c157 h) (add 20 (c207 h) (add 0 (c189 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c480 : Cut (flags t) 67248144 33554432 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 10 (c470 h st hn) (add 18 (c471 h st hn) (add 2 (c477 h st hn) (add 9 (c98 h st) (add 11 (c1 h) (add 19 (c298 h) (add 33 (c478 h st hn) (add 5 (c193 h) (add 34 (c263 h) (add 6 (c479 h st hn) (add 20 (c246 h) (add 27 (c227 h) (add 0 (c178 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c481 : Cut (flags t) 2064 33947648 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 2 (c86 h st) (add 0 (c100 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c482 : Cut (flags t) 67117072 33816576 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 12 (c437 h st hn) (add 10 (c470 h st hn) (add 17 (c480 h st hn) (add 27 (c18 h) (add 6 (c351 h st) (add 34 (c251 h) (add 11 (c481 h st) (add 9 (c1 h) (add 0 (c199 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c483 : Cut (flags t) 67117072 33554432 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 10 (c470 h st hn) (add 17 (c480 h st hn) (add 27 (c18 h) (add 6 (c351 h st) (add 34 (c251 h) (add 18 (c482 h st hn) (add 2 (c418 h st) (add 11 (c30 h) (add 9 (c1 h) (add 33 (c176 h) (add 20 (c49 h) (add 19 (c152 h) (add 5 (c301 h st) (add 0 (c159 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c484 : Cut (flags t) 512 67108900 := propagate (add 41 (c349 h st hn) (add 12 (c437 h st hn) (add 19 (c33 h) (add 0 (c301 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c485 : Cut (flags t) 8720 33554432 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 10 (c470 h st hn) (add 26 (c483 h st hn) (add 17 (c17 h) (add 18 (c471 h st hn) (add 27 (c20 h) (add 20 (c149 h) (add 2 (c98 h st) (add 5 (c484 h st hn) (add 6 (c66 h st) (add 34 (c236 h) (add 11 (c199 h) (add 33 (c217 h) (add 19 (c148 h) (add 0 (c478 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c486 : Cut (flags t) 8240 33554436 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 41 (c349 h st hn) (add 12 (c437 h st hn) (add 9 (c485 h st hn) (add 10 (c470 h st hn) (add 26 (c483 h st hn) (add 17 (c17 h) (add 27 (c20 h) (add 20 (c149 h) (add 18 (c471 h st hn) (add 19 (c10 h) (add 11 (c1 h) (add 6 (c66 h st) (add 33 (c217 h) (add 34 (c236 h) (add 0 (c147 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c487 : Cut (flags t) 8724817936 17281844772 := propagate (add 41 (c349 h st hn) (add 12 (c437 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 6 (c212 hn) (add 0 (c214 hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c488 : Cut (flags t) 8208 33554436 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 10 (c470 h st hn) (add 9 (c485 h st hn) (add 11 (c1 h) (add 26 (c483 h st hn) (add 17 (c17 h) (add 18 (c471 h st hn) (add 27 (c20 h) (add 20 (c149 h) (add 19 (c10 h) (add 5 (c486 h st hn) (add 33 (c35 h) (add 34 (c263 h) (add 0 (c487 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c489 : Cut (flags t) 532496 33554432 := propagate (add 12 (c437 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 2 (c488 h st hn) (add 10 (c470 h st hn) (add 9 (c485 h st hn) (add 11 (c1 h) (add 26 (c483 h st hn) (add 17 (c17 h) (add 27 (c20 h) (add 20 (c149 h) (add 33 (c110 h st) (add 34 (c263 h) (add 6 (c215 h) (add 0 (c207 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c490 : Cut (flags t) 8208 33554432 := propagate (add 1 (c415 h st) (add 41 (c349 h st hn) (add 12 (c437 h st hn) (add 3 (c414 h st) (add 10 (c470 h st hn) (add 26 (c483 h st hn) (add 9 (c485 h st hn) (add 11 (c1 h) (add 19 (c489 h st hn) (add 33 (c37 h) (add 5 (c33 h) (add 0 (c217 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c491 : Cut (flags t) 8192 101187584 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 4 (c490 h st hn) (add 2 (c302 h st) (add 10 (c470 h st hn) (add 9 (c312 h st) (add 11 (c1 h) (add 17 (c101 h st) (add 27 (c20 h) (add 20 (c149 h) (add 33 (c37 h) (add 5 (c33 h) (add 18 (c355 h st) (add 34 (c263 h) (add 6 (c66 h st) (add 0 (c202 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c492 : Cut (flags t) 8224 100663296 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 10 (c470 h st hn) (add 4 (c490 h st hn) (add 2 (c302 h st) (add 9 (c312 h st) (add 11 (c1 h) (add 17 (c101 h st) (add 19 (c491 h st hn) (add 33 (c111 h st) (add 34 (c263 h) (add 18 (c219 h) (add 27 (c20 h) (add 20 (c149 h) (add 6 (c66 h st) (add 0 (c216 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c493 : Cut (flags t) 8192 100663296 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 4 (c490 h st hn) (add 2 (c302 h st) (add 10 (c470 h st hn) (add 9 (c312 h st) (add 11 (c1 h) (add 17 (c101 h st) (add 27 (c20 h) (add 20 (c149 h) (add 19 (c491 h st hn) (add 33 (c111 h st) (add 18 (c219 h) (add 34 (c263 h) (add 5 (c492 h st hn) (add 6 (c0 h) (add 0 (c213 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c494 : Cut (flags t) 8589942784 34603008 := propagate (add 12 (c437 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 26 (c493 h st hn) (add 4 (c490 h st hn) (add 5 (c190 h) (add 6 (c66 h st) (add 10 (c470 h st hn) (add 2 (c302 h st) (add 9 (c312 h st) (add 11 (c1 h) (add 34 (c263 h) (add 17 (c101 h st) (add 19 (c298 h) (add 18 (c355 h st) (add 27 (c230 h) (add 0 (c123 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c495 : Cut (flags t) 8658233440 17348167188 := propagate (add 41 (c349 h st hn) (add 12 (c437 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 18 (c195 hn) (add 0 (c192 hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c496 : Cut (flags t) 8589942784 33554432 := propagate (add 12 (c437 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 4 (c490 h st hn) (add 2 (c302 h st) (add 10 (c470 h st hn) (add 9 (c312 h st) (add 11 (c1 h) (add 17 (c101 h st) (add 26 (c493 h st hn) (add 19 (c298 h) (add 5 (c190 h) (add 34 (c263 h) (add 6 (c66 h st) (add 20 (c494 h st hn) (add 27 (c149 h) (add 0 (c495 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c497 : Cut (flags t) 8192 33554432 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 12 (c437 h st hn) (add 10 (c470 h st hn) (add 4 (c490 h st hn) (add 2 (c302 h st) (add 9 (c312 h st) (add 11 (c1 h) (add 17 (c101 h st) (add 26 (c493 h st hn) (add 19 (c298 h) (add 33 (c496 h st hn) (add 18 (c478 h st hn) (add 0 (c154 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c498 : Cut (flags t) 67117056 0 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 12 (c437 h st hn) (add 25 (c497 h st hn) (add 4 (c127 h) (add 2 (c302 h st) (add 10 (c470 h st hn) (add 33 (c55 h) (add 27 (c23 h) (add 11 (c146 h) (add 18 (c31 h) (add 34 (c238 h) (add 17 (c86 h st) (add 9 (c118 h st) (add 20 (c128 h) (add 19 (c298 h) (add 0 (c95 h st) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c499 : Cut (flags t) 8192 524288 := propagate (add 3 (c414 h st) (add 1 (c415 h st) (add 12 (c437 h st hn) (add 41 (c349 h st hn) (add 26 (c498 h st hn) (add 25 (c497 h st hn) (add 4 (c127 h) (add 2 (c302 h st) (add 10 (c470 h st hn) (add 33 (c37 h) (add 5 (c33 h) (add 11 (c223 h) (add 34 (c263 h) (add 6 (c66 h st) (add 18 (c31 h) (add 17 (c86 h st) (add 20 (c294 h st) (add 9 (c172 h) (add 27 (c149 h) (add 0 (c173 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c500 : Cut (flags t) 8624154720 17381459476 := propagate (add 41 (c349 h st hn) (add 12 (c437 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 20 (c175 hn) (add 0 (c128 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c501 : Cut (flags t) 8589944832 0 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 25 (c497 h st hn) (add 4 (c127 h) (add 2 (c302 h st) (add 18 (c31 h) (add 17 (c86 h st) (add 9 (c172 h) (add 34 (c238 h) (add 19 (c499 h st hn) (add 26 (c498 h st hn) (add 10 (c470 h st hn) (add 5 (c174 h) (add 6 (c66 h st) (add 27 (c224 h) (add 0 (c500 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c502 : Cut (flags t) 10240 0 := propagate (add 41 (c349 h st hn) (add 3 (c414 h st) (add 1 (c415 h st) (add 12 (c437 h st hn) (add 19 (c499 h st hn) (add 26 (c498 h st hn) (add 25 (c497 h st hn) (add 4 (c127 h) (add 2 (c302 h st) (add 10 (c470 h st hn) (add 18 (c31 h) (add 34 (c238 h) (add 17 (c86 h st) (add 33 (c501 h st hn) (add 5 (c35 h) (add 20 (c129 h) (add 6 (c66 h st) (add 27 (c128 h) (add 0 (c119 h st) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c503 : Cut (flags t) 8192 0 := propagate (add 12 (c437 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 10 (c470 h st hn) (add 25 (c497 h st hn) (add 4 (c127 h) (add 2 (c302 h st) (add 26 (c498 h st hn) (add 19 (c499 h st hn) (add 11 (c502 h st hn) (add 9 (c1 h) (add 33 (c223 h) (add 17 (c112 h st) (add 18 (c16 h) (add 0 (c78 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c504 : Cut (flags t) 33554432 16 := propagate (add 13 (c503 h st hn) (add 12 (c437 h st hn) (add 1 (c415 h st) (add 2 (c302 h st) (add 10 (c316 h st) (add 9 (c3 h) (add 11 (c5 h) (add 17 (c172 h) (add 18 (c31 h) (add 0 (c86 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c505 : Cut (flags t) 0 67108880 := propagate (add 41 (c349 h st hn) (add 1 (c415 h st) (add 12 (c437 h st hn) (add 13 (c503 h st hn) (add 3 (c414 h st) (add 2 (c302 h st) (add 25 (c504 h st hn) (add 9 (c312 h st) (add 10 (c3 h) (add 11 (c4 h) (add 18 (c85 h st) (add 17 (c101 h st) (add 19 (c326 h st) (add 33 (c219 h) (add 5 (c35 h) (add 27 (c109 h st) (add 6 (c66 h st) (add 20 (c70 h st) (add 34 (c82 h st) (add 0 (c51 h) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c506 : Cut (flags t) 0 33554452 := propagate (add 1 (c415 h st) (add 3 (c414 h st) (add 13 (c503 h st hn) (add 12 (c437 h st hn) (add 9 (c312 h st) (add 11 (c4 h) (add 10 (c3 h) (add 17 (c101 h st) (add 18 (c85 h st) (add 26 (c505 h st hn) (add 33 (c333 h st) (add 0 (c52 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c507 : Cut (flags t) 0 16 := propagate (add 2 (c302 h st) (add 25 (c504 h st hn) (add 0 (c506 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c508 : Cut (flags t) 33554432 0 := propagate (add 4 (c507 h st hn) (add 0 (c127 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c509 : Cut (flags t) 201329664 0 := propagate (add 25 (c508 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 4 (c507 h st hn) (add 18 (c30 h) (add 2 (c85 h st) (add 17 (c481 h st) (add 6 (c351 h st) (add 0 (c226 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c510 : Cut (flags t) 68291588 0 := propagate (add 4 (c507 h st hn) (add 12 (c437 h st hn) (add 6 (c186 h) (add 33 (c271 h) (add 5 (c66 h st) (add 0 (c133 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c511 : Cut (flags t) 67111936 0 := propagate (add 25 (c508 h st hn) (add 1 (c415 h st) (add 4 (c507 h st hn) (add 13 (c503 h st hn) (add 18 (c30 h) (add 2 (c85 h st) (add 17 (c481 h st) (add 27 (c509 h st hn) (add 20 (c255 h) (add 0 (c510 h st hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c512 : Cut (flags t) 1051648 0 := propagate (add 12 (c437 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 25 (c508 h st hn) (add 4 (c507 h st hn) (add 18 (c30 h) (add 17 (c481 h st) (add 26 (c511 h st hn) (add 19 (c161 h) (add 2 (c85 h st) (add 27 (c222 h) (add 33 (c259 h) (add 0 (c114 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c513 : Cut (flags t) 3072 0 := propagate (add 25 (c508 h st hn) (add 1 (c415 h st) (add 4 (c507 h st hn) (add 13 (c503 h st hn) (add 12 (c437 h st hn) (add 18 (c30 h) (add 17 (c481 h st) (add 2 (c85 h st) (add 26 (c511 h st hn) (add 19 (c161 h) (add 20 (c512 h st hn) (add 27 (c255 h) (add 6 (c209 h) (add 5 (c66 h st) (add 0 (c71 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c514 : Cut (flags t) 2048 67108864 := propagate (add 12 (c437 h st hn) (add 1 (c415 h st) (add 4 (c507 h st hn) (add 25 (c508 h st hn) (add 3 (c414 h st) (add 13 (c503 h st hn) (add 10 (c513 h st hn) (add 9 (c3 h) (add 2 (c98 h st) (add 18 (c30 h) (add 17 (c481 h st) (add 27 (c20 h) (add 5 (c484 h st hn) (add 6 (c66 h st) (add 33 (c217 h) (add 34 (c251 h) (add 19 (c350 h st hn) (add 20 (c198 h) (add 0 (c129 h) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c515 : Cut (flags t) 8658225728 135005220 := propagate (add 4 (c507 h st hn) (add 41 (c349 h st hn) (add 25 (c508 h st hn) (add 13 (c503 h st hn) (add 12 (c437 h st hn) (add 1 (c415 h st) (add 3 (c414 h st) (add 34 (c185 hn) (add 0 (c270 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c516 : Cut (flags t) 1050624 0 := propagate (add 13 (c503 h st hn) (add 25 (c508 h st hn) (add 3 (c414 h st) (add 1 (c415 h st) (add 12 (c437 h st hn) (add 4 (c507 h st hn) (add 26 (c514 h st hn) (add 10 (c513 h st hn) (add 9 (c3 h) (add 2 (c98 h st) (add 18 (c30 h) (add 17 (c481 h st) (add 27 (c160 h) (add 19 (c145 h) (add 6 (c269 h) (add 33 (c131 h) (add 5 (c193 h) (add 0 (c515 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c517 : Cut (flags t) 2048 0 := propagate (add 12 (c437 h st hn) (add 1 (c415 h st) (add 25 (c508 h st hn) (add 4 (c507 h st hn) (add 13 (c503 h st hn) (add 41 (c349 h st hn) (add 3 (c414 h st) (add 18 (c30 h) (add 10 (c513 h st hn) (add 9 (c3 h) (add 2 (c98 h st) (add 26 (c514 h st hn) (add 20 (c516 h st hn) (add 34 (c198 h) (add 6 (c236 h) (add 5 (c66 h st) (add 27 (c40 h) (add 0 (c157 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c518 : Cut (flags t) 0 1024 := propagate (add 11 (c517 h st hn) (add 12 (c437 h st hn) (add 13 (c503 h st hn) (add 1 (c415 h st) (add 0 (c5 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c519 : Cut (flags t) 0 512 := propagate (add 11 (c517 h st hn) (add 12 (c437 h st hn) (add 13 (c503 h st hn) (add 1 (c415 h st) (add 0 (c4 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c520 : Cut (flags t) 131072 0 := propagate (add 9 (c519 h st hn) (add 10 (c518 h st hn) (add 0 (c48 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c521 : Cut (flags t) 4 0 := propagate (add 9 (c519 h st hn) (add 25 (c508 h st hn) (add 3 (c414 h st) (add 4 (c507 h st hn) (add 1 (c415 h st) (add 0 (c98 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c522 : Cut (flags t) 0 0 := propagate (add 17 (c520 h st hn) (add 2 (c521 h st hn) (add 1 (c415 h st) (add 10 (c518 h st hn) (add 0 (c84 h st) (nil (flags t))))))) (by decide +kernel)
include h st in
theorem cover : Canon 20 t := by
  by_contra hn
  exact c522 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K20
