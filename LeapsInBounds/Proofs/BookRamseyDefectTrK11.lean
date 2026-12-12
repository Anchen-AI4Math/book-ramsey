module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K11
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 11 t) (st : Stable 11 t) (hn : ¬ Canon 11 t)
include h in
private theorem c0 : Cut (flags t) 0 918020 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c1 : Cut (flags t) 0 1442308 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c2 : Cut (flags t) 0 1704452 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c3 : Cut (flags t) 0 1835524 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c4 : Cut (flags t) 0 1966084 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c5 : Cut (flags t) 1835008 0 := h.colCut 2 1 (by decide +kernel)
include h in
private theorem c6 : Cut (flags t) 0 201458696 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c7 : Cut (flags t) 0 234882056 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c8 : Cut (flags t) 0 235013120 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c9 : Cut (flags t) 234881024 0 := h.colCut 3 2 (by decide +kernel)
include h in
private theorem c10 : Cut (flags t) 0 8623753232 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c11 : Cut (flags t) 0 17213687824 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c12 : Cut (flags t) 0 25770067984 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c13 : Cut (flags t) 0 25803360272 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 0 25803620368 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 0 25803622400 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 25770065920 0 := h.colCut 4 1 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 0 2207680303136 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 0 2207680823328 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 0 2207680827392 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 0 2216338391104 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 0 2216338399232 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 12386 0 := h.pairCut 0 1 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 793088 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 67245568 0 := h.pairCut 1 3 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 101449776 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 101455872 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 8589934640 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 8589940736 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 8590721024 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c30 : Cut (flags t) 8690597888 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c31 : Cut (flags t) 17179869264 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c32 : Cut (flags t) 17179879424 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 17181179904 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c34 : Cut (flags t) 17347641344 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c35 : Cut (flags t) 1585248 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c36 : Cut (flags t) 201338976 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c37 : Cut (flags t) 25769816160 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c38 : Cut (flags t) 2199023255648 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c39 : Cut (flags t) 2199023267840 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c40 : Cut (flags t) 2199024828416 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c41 : Cut (flags t) 32 64 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c42 : Cut (flags t) 4192 8192 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c43 : Cut (flags t) 4096 8288 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c44 : Cut (flags t) 536672 1048576 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c45 : Cut (flags t) 524384 1060864 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c46 : Cut (flags t) 536576 1048672 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c47 : Cut (flags t) 67121248 135790592 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c48 : Cut (flags t) 68681824 134230016 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c49 : Cut (flags t) 67108960 135802880 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c50 : Cut (flags t) 8589946976 17382768640 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c51 : Cut (flags t) 16 32 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c52 : Cut (flags t) 2096 4096 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c53 : Cut (flags t) 2048 4144 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c54 : Cut (flags t) 262192 530432 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c55 : Cut (flags t) 268288 524336 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c56 : Cut (flags t) 262144 530480 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c57 : Cut (flags t) 34340912 67115008 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c58 : Cut (flags t) 33560576 67895344 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c59 : Cut (flags t) 34340864 67115056 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c60 : Cut (flags t) 4 512 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c61 : Cut (flags t) 8 1536 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c62 : Cut (flags t) 12 1024 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c63 : Cut (flags t) 16 3584 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c64 : Cut (flags t) 40 6656 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c65 : Cut (flags t) 32 7680 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c66 : Cut (flags t) 4 8 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c67 : Cut (flags t) 512 1036 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c68 : Cut (flags t) 263680 33554444 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c69 : Cut (flags t) 262144 33555980 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c70 : Cut (flags t) 787968 67108876 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c71 : Cut (flags t) 786432 67110412 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c72 : Cut (flags t) 525824 100663308 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c73 : Cut (flags t) 524288 100664844 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c74 : Cut (flags t) 1312256 201326604 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c75 : Cut (flags t) 1310720 201328140 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c76 : Cut (flags t) 104 12800 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c77 : Cut (flags t) 96 13824 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c78 : Cut (flags t) 272480 529948 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c79 : Cut (flags t) 33564768 67900956 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c80 : Cut (flags t) 8658093664 17348440076 := symCut h.toModel st (![0,1,3,2,4,6,5]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c81 : Cut (flags t) 1579008 201328188 := symCut h.toModel st (![0,1,3,2,5,4,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c82 : Cut (flags t) 17213954048 2199225894460 := symCut h.toModel st (![0,1,3,2,5,4,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c83 : Cut (flags t) 24 3072 := symCut h.toModel st (![1,0,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c84 : Cut (flags t) 40 7168 := symCut h.toModel st (![1,0,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c85 : Cut (flags t) 275048 33557524 := symCut h.toModel st (![1,0,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c86 : Cut (flags t) 1323624 201329684 := symCut h.toModel st (![1,0,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c87 : Cut (flags t) 1315400 201337908 := symCut h.toModel st (![1,0,3,2,4,6,5]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c88 : Cut (flags t) 104 13312 := symCut h.toModel st (![1,0,3,2,5,4,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c89 : Cut (flags t) 273000 67114004 := symCut h.toModel st (![1,0,3,2,5,4,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c90 : Cut (flags t) 535144 100668436 := symCut h.toModel st (![1,0,3,2,5,4,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c91 : Cut (flags t) 1583720 201331732 := symCut h.toModel st (![1,0,3,2,5,4,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c92 : Cut (flags t) 1583200 201332252 := symCut h.toModel st (![1,0,3,2,5,4,6]) (![0,2,1]) (by decide +kernel)
include h in
private theorem c93 : Cut (flags t) 112 234881024 := h.momentCut {4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c94 : Cut (flags t) 15360 0 := h.momentCut {3,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c95 : Cut (flags t) 1032 0 := h.momentCut {0,1,3} {0} (1) (by decide +kernel)
include hn in
private theorem c96 : Cut (flags t) 928864 2225028993566 := reject hn (by decide +kernel)
include hn in
private theorem c97 : Cut (flags t) 33829480 2224996092950 := reject hn (by decide +kernel)
include hn in
private theorem c98 : Cut (flags t) 33830496 2224996091934 := reject hn (by decide +kernel)
include hn in
private theorem c99 : Cut (flags t) 33830512 2224996091918 := reject hn (by decide +kernel)
include h in
private theorem c100 : Cut (flags t) 14848 0 := h.momentCut {2,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c101 : Cut (flags t) 33947648 3584 := h.momentCut {2,3,4} {2} (1) (by decide +kernel)
include h in
private theorem c102 : Cut (flags t) 33960552 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c103 : Cut (flags t) 33947648 17315135488 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include hn in
private theorem c104 : Cut (flags t) 34088560 2224995833870 := reject hn (by decide +kernel)
include hn in
private theorem c105 : Cut (flags t) 34089576 2224995832854 := reject hn (by decide +kernel)
include h in
private theorem c106 : Cut (flags t) 33557504 26 := h.momentCut {1,3,4} {2} (1) (by decide +kernel)
include hn in
private theorem c107 : Cut (flags t) 34219120 2224995703310 := reject hn (by decide +kernel)
include hn in
private theorem c108 : Cut (flags t) 34220128 2224995702302 := reject hn (by decide +kernel)
include h in
private theorem c109 : Cut (flags t) 8258 135267852 := h.momentCut {0,1,6} ∅ (1) (by decide +kernel)
include h in
private theorem c110 : Cut (flags t) 34220648 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c111 : Cut (flags t) 34224192 2224995698238 := reject hn (by decide +kernel)
include h in
private theorem c112 : Cut (flags t) 786432 6656 := h.momentCut {2,4,5} {1} (1) (by decide +kernel)
include h in
private theorem c113 : Cut (flags t) 1026 0 := h.momentCut {0,1,3} {0} (1) (by decide +kernel)
include h in
private theorem c114 : Cut (flags t) 786432 52 := h.momentCut {2,4,5} {1} (1) (by decide +kernel)
include h in
private theorem c115 : Cut (flags t) 1057280 17180133376 := h.momentCut {1,2,6} {0} (1) (by decide +kernel)
include hn in
private theorem c116 : Cut (flags t) 34747504 2224995174926 := reject hn (by decide +kernel)
include hn in
private theorem c117 : Cut (flags t) 34748512 2224995173918 := reject hn (by decide +kernel)
include hn in
private theorem c118 : Cut (flags t) 34878560 2224995043870 := reject hn (by decide +kernel)
include hn in
private theorem c119 : Cut (flags t) 34878576 2224995043854 := reject hn (by decide +kernel)
include h in
private theorem c120 : Cut (flags t) 34996224 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c121 : Cut (flags t) 1572864 201457664 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c122 : Cut (flags t) 1572864 12800 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c123 : Cut (flags t) 35267696 2224994654734 := reject hn (by decide +kernel)
include hn in
private theorem c124 : Cut (flags t) 67513440 2224962408990 := reject hn (by decide +kernel)
include hn in
private theorem c125 : Cut (flags t) 67906656 2224962015774 := reject hn (by decide +kernel)
include h in
private theorem c126 : Cut (flags t) 68026368 0 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c127 : Cut (flags t) 14448 0 := h.momentCut {4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c128 : Cut (flags t) 1310720 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include hn in
private theorem c129 : Cut (flags t) 68553824 2224961368606 := reject hn (by decide +kernel)
include hn in
private theorem c130 : Cut (flags t) 68562016 2224961360414 := reject hn (by decide +kernel)
include h in
private theorem c131 : Cut (flags t) 68564080 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c132 : Cut (flags t) 100935264 2224928987166 := reject hn (by decide +kernel)
include h in
private theorem c133 : Cut (flags t) 67108904 655364 := h.momentCut {0,3,5} {2} (1) (by decide +kernel)
include hn in
private theorem c134 : Cut (flags t) 100938312 2224928984118 := reject hn (by decide +kernel)
include h in
private theorem c135 : Cut (flags t) 100663296 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c136 : Cut (flags t) 101197424 2224928725006 := reject hn (by decide +kernel)
include h in
private theorem c137 : Cut (flags t) 67108904 5122 := h.momentCut {0,3,5} {2} (1) (by decide +kernel)
include h in
private theorem c138 : Cut (flags t) 101318656 0 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c139 : Cut (flags t) 101449728 2216338391040 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c140 : Cut (flags t) 100663296 917504 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c141 : Cut (flags t) 112 14336 := h.momentCut {4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c142 : Cut (flags t) 101849672 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c143 : Cut (flags t) 101852272 2224928070158 := reject hn (by decide +kernel)
include hn in
private theorem c144 : Cut (flags t) 101853280 2224928069150 := reject hn (by decide +kernel)
include hn in
private theorem c145 : Cut (flags t) 101853282 2224928069148 := reject hn (by decide +kernel)
include h in
private theorem c146 : Cut (flags t) 101856368 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c147 : Cut (flags t) 101857376 2224928065054 := reject hn (by decide +kernel)
include h in
private theorem c148 : Cut (flags t) 1310720 10752 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include hn in
private theorem c149 : Cut (flags t) 101975648 2224927946782 := reject hn (by decide +kernel)
include hn in
private theorem c150 : Cut (flags t) 101978696 2224927943734 := reject hn (by decide +kernel)
include hn in
private theorem c151 : Cut (flags t) 101983328 2224927939102 := reject hn (by decide +kernel)
include h in
private theorem c152 : Cut (flags t) 1057280 2199023783936 := h.momentCut {1,2,6} {0} (1) (by decide +kernel)
include hn in
private theorem c153 : Cut (flags t) 101986400 2224927936030 := reject hn (by decide +kernel)
include h in
private theorem c154 : Cut (flags t) 1310720 84 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c155 : Cut (flags t) 1057280 134349824 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c156 : Cut (flags t) 67113984 655872 := h.momentCut {1,3,5} {2} (1) (by decide +kernel)
include h in
private theorem c157 : Cut (flags t) 101987936 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c158 : Cut (flags t) 101988448 2224927933982 := reject hn (by decide +kernel)
include h in
private theorem c159 : Cut (flags t) 528896 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include hn in
private theorem c160 : Cut (flags t) 102245488 2224927676942 := reject hn (by decide +kernel)
include hn in
private theorem c161 : Cut (flags t) 102246496 2224927675934 := reject hn (by decide +kernel)
include h in
private theorem c162 : Cut (flags t) 1056834 134349832 := h.momentCut {0,1,2,6} ∅ (1) (by decide +kernel)
include h in
private theorem c163 : Cut (flags t) 134226944 17213425664 := h.momentCut {1,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c164 : Cut (flags t) 786432 100794368 := h.momentCut {2,4,5} {1} (1) (by decide +kernel)
include h in
private theorem c165 : Cut (flags t) 134226944 2199090368512 := h.momentCut {1,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c166 : Cut (flags t) 134217800 1179652 := h.momentCut {0,3,6} {2} (1) (by decide +kernel)
include hn in
private theorem c167 : Cut (flags t) 168048224 2224861874206 := reject hn (by decide +kernel)
include h in
private theorem c168 : Cut (flags t) 168048240 0 := h.totalCut (by decide +kernel)
include h in
private theorem c169 : Cut (flags t) 168165376 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c170 : Cut (flags t) 168433728 2224861488702 := reject hn (by decide +kernel)
include hn in
private theorem c171 : Cut (flags t) 168433730 2224861488700 := reject hn (by decide +kernel)
include hn in
private theorem c172 : Cut (flags t) 168437856 2224861484574 := reject hn (by decide +kernel)
include hn in
private theorem c173 : Cut (flags t) 168437858 2224861484572 := reject hn (by decide +kernel)
include hn in
private theorem c174 : Cut (flags t) 168441920 2224861480510 := reject hn (by decide +kernel)
include hn in
private theorem c175 : Cut (flags t) 168441922 2224861480508 := reject hn (by decide +kernel)
include h in
private theorem c176 : Cut (flags t) 168951808 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c177 : Cut (flags t) 169082880 2207680823296 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c178 : Cut (flags t) 169351232 2224860571198 := reject hn (by decide +kernel)
include hn in
private theorem c179 : Cut (flags t) 169351234 2224860571196 := reject hn (by decide +kernel)
include hn in
private theorem c180 : Cut (flags t) 169355360 2224860567070 := reject hn (by decide +kernel)
include hn in
private theorem c181 : Cut (flags t) 169355362 2224860567068 := reject hn (by decide +kernel)
include h in
private theorem c182 : Cut (flags t) 169355880 0 := h.totalCut (by decide +kernel)
include h in
private theorem c183 : Cut (flags t) 167772160 88 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include hn in
private theorem c184 : Cut (flags t) 169359424 2224860563006 := reject hn (by decide +kernel)
include hn in
private theorem c185 : Cut (flags t) 169359426 2224860563004 := reject hn (by decide +kernel)
include hn in
private theorem c186 : Cut (flags t) 201722976 2224828199454 := reject hn (by decide +kernel)
include hn in
private theorem c187 : Cut (flags t) 201731168 2224828191262 := reject hn (by decide +kernel)
include h in
private theorem c188 : Cut (flags t) 134226944 1180160 := h.momentCut {1,3,6} {2} (1) (by decide +kernel)
include hn in
private theorem c189 : Cut (flags t) 202640480 2224827281950 := reject hn (by decide +kernel)
include hn in
private theorem c190 : Cut (flags t) 202648672 2224827273758 := reject hn (by decide +kernel)
include h in
private theorem c191 : Cut (flags t) 202506240 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c192 : Cut (flags t) 131584 67637248 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c193 : Cut (flags t) 8589934592 6144 := h.momentCut {4,5} {1,2} (1) (by decide +kernel)
include h in
private theorem c194 : Cut (flags t) 132096 67637248 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c195 : Cut (flags t) 8589934592 48 := h.momentCut {4,5} {1,2} (1) (by decide +kernel)
include hn in
private theorem c196 : Cut (flags t) 8590601312 2216439321118 := reject hn (by decide +kernel)
include h in
private theorem c197 : Cut (flags t) 8591245312 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c198 : Cut (flags t) 8591507456 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c199 : Cut (flags t) 8624024168 2216405898262 := reject hn (by decide +kernel)
include h in
private theorem c200 : Cut (flags t) 8624144384 2216338391040 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c201 : Cut (flags t) 8624681056 2216405241374 := reject hn (by decide +kernel)
include hn in
private theorem c202 : Cut (flags t) 8624682080 2216405240350 := reject hn (by decide +kernel)
include h in
private theorem c203 : Cut (flags t) 132608 0 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c204 : Cut (flags t) 8657436672 2216338391040 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c205 : Cut (flags t) 8657571328 2216338391040 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c206 : Cut (flags t) 8657698816 0 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c207 : Cut (flags t) 8658226272 2216371696158 := reject hn (by decide +kernel)
include hn in
private theorem c208 : Cut (flags t) 8658233440 2216371688990 := reject hn (by decide +kernel)
include hn in
private theorem c209 : Cut (flags t) 8658233442 2216371688988 := reject hn (by decide +kernel)
include hn in
private theorem c210 : Cut (flags t) 8658234464 2216371687966 := reject hn (by decide +kernel)
include h in
private theorem c211 : Cut (flags t) 1536 67637248 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c212 : Cut (flags t) 135397376 2199090888704 := h.momentCut {2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c213 : Cut (flags t) 8757850728 0 := h.totalCut (by decide +kernel)
include h in
private theorem c214 : Cut (flags t) 8757982816 0 := h.totalCut (by decide +kernel)
include h in
private theorem c215 : Cut (flags t) 8758372448 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c216 : Cut (flags t) 8791261184 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include hn in
private theorem c217 : Cut (flags t) 17180275808 2207849646622 := reject hn (by decide +kernel)
include h in
private theorem c218 : Cut (flags t) 132096 135274496 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c219 : Cut (flags t) 17181442048 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c220 : Cut (flags t) 17213567592 2207816354838 := reject hn (by decide +kernel)
include hn in
private theorem c221 : Cut (flags t) 17213698664 2207816223766 := reject hn (by decide +kernel)
include h in
private theorem c222 : Cut (flags t) 17213695488 2207680823296 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c223 : Cut (flags t) 17213816832 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c224 : Cut (flags t) 514 0 := h.momentCut {0,1,2} {0} (1) (by decide +kernel)
include h in
private theorem c225 : Cut (flags t) 17213423616 1441792 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include hn in
private theorem c226 : Cut (flags t) 17214088288 2207815834142 := reject hn (by decide +kernel)
include hn in
private theorem c227 : Cut (flags t) 17214091328 2207815831102 := reject hn (by decide +kernel)
include hn in
private theorem c228 : Cut (flags t) 17214092352 2207815830078 := reject hn (by decide +kernel)
include hn in
private theorem c229 : Cut (flags t) 17214486112 2207815436318 := reject hn (by decide +kernel)
include h in
private theorem c230 : Cut (flags t) 17214603264 2207680823296 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c231 : Cut (flags t) 131584 135274496 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c232 : Cut (flags t) 17180131328 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include hn in
private theorem c233 : Cut (flags t) 17247380576 2207782541854 := reject hn (by decide +kernel)
include hn in
private theorem c234 : Cut (flags t) 17247384136 2207782538294 := reject hn (by decide +kernel)
include h in
private theorem c235 : Cut (flags t) 67113984 42 := h.momentCut {1,3,5} {2} (1) (by decide +kernel)
include h in
private theorem c236 : Cut (flags t) 67764224 2199158521856 := h.momentCut {2,3,5} {0} (1) (by decide +kernel)
include h in
private theorem c237 : Cut (flags t) 17180917760 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include hn in
private theorem c238 : Cut (flags t) 17248160864 2207781761566 := reject hn (by decide +kernel)
include hn in
private theorem c239 : Cut (flags t) 17248163904 2207781758526 := reject hn (by decide +kernel)
include hn in
private theorem c240 : Cut (flags t) 17248163906 2207781758524 := reject hn (by decide +kernel)
include h in
private theorem c241 : Cut (flags t) 131080 33816592 := h.momentCut {0,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c242 : Cut (flags t) 17280532480 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c243 : Cut (flags t) 17314480128 2207680823296 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c244 : Cut (flags t) 17314749504 2207715172926 := reject hn (by decide +kernel)
include h in
private theorem c245 : Cut (flags t) 17179869184 80 := h.momentCut {4,6} {1,2} (1) (by decide +kernel)
include h in
private theorem c246 : Cut (flags t) 17179869184 10240 := h.momentCut {4,6} {1,2} (1) (by decide +kernel)
include h in
private theorem c247 : Cut (flags t) 17381195776 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c248 : Cut (flags t) 25838095456 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c249 : Cut (flags t) 2199057076808 25972845622 := reject hn (by decide +kernel)
include h in
private theorem c250 : Cut (flags t) 1536 135274496 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include hn in
private theorem c251 : Cut (flags t) 2199057471552 25972450878 := reject hn (by decide +kernel)
include hn in
private theorem c252 : Cut (flags t) 2199057471554 25972450876 := reject hn (by decide +kernel)
include h in
private theorem c253 : Cut (flags t) 2199123918848 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c254 : Cut (flags t) 2199191027712 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c255 : Cut (flags t) 2216203124736 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include h st in
private theorem c256 : Cut (flags t) 8589934592 32 := propagate (add 4 (c51 h st) (add 0 (c195 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c257 : Cut (flags t) 2199023255584 0 := propagate (add 6 (c41 h st) (add 0 (c38 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c258 : Cut (flags t) 2199023255552 4096 := propagate (add 5 (c257 h st) (add 33 (c256 h st) (add 4 (c51 h st) (add 34 (c255 h) (add 11 (c53 h st) (add 18 (c12 h) (add 25 (c13 h) (add 19 (c56 h st) (add 26 (c253 h) (add 0 (c59 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c259 : Cut (flags t) 2199023779840 2048 := propagate (add 5 (c257 h st) (add 4 (c51 h st) (add 33 (c256 h st) (add 34 (c255 h) (add 25 (c13 h) (add 27 (c254 h) (add 18 (c12 h) (add 12 (c258 h st) (add 13 (c39 h) (add 20 (c5 h) (add 2 (c114 h) (add 9 (c60 h st) (add 3 (c66 h st) (add 10 (c250 h) (add 0 (c62 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c260 : Cut (flags t) 2199023255616 1051648 := propagate (add 5 (c257 h st) (add 4 (c51 h st) (add 33 (c256 h st) (add 34 (c255 h) (add 18 (c12 h) (add 25 (c13 h) (add 27 (c254 h) (add 17 (c103 h) (add 19 (c259 h st) (add 26 (c253 h) (add 12 (c258 h st) (add 13 (c39 h) (add 3 (c6 h) (add 9 (c61 h st) (add 2 (c62 h st) (add 1 (c224 h) (add 0 (c249 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c261 : Cut (flags t) 2199023255616 1050624 := propagate (add 19 (c259 h st) (add 5 (c257 h st) (add 4 (c51 h st) (add 33 (c256 h st) (add 34 (c255 h) (add 25 (c13 h) (add 27 (c254 h) (add 18 (c12 h) (add 12 (c258 h st) (add 13 (c39 h) (add 17 (c103 h) (add 10 (c260 h st hn) (add 3 (c95 h) (add 9 (c250 h) (add 2 (c66 h st) (add 0 (c2 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c262 : Cut (flags t) 1312256 201326592 := propagate (add 3 (c95 h) (add 2 (c66 h st) (add 0 (c74 h st) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c263 : Cut (flags t) 1315400 201337904 := propagate (add 2 (c87 h st) (add 0 (c62 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c264 : Cut (flags t) 2199023255616 2048 := propagate (add 12 (c258 h st) (add 13 (c39 h) (add 5 (c257 h st) (add 33 (c256 h st) (add 4 (c51 h st) (add 34 (c255 h) (add 18 (c12 h) (add 25 (c13 h) (add 26 (c253 h) (add 27 (c254 h) (add 20 (c261 h st hn) (add 17 (c120 h) (add 9 (c148 h) (add 10 (c262 h st) (add 3 (c6 h) (add 0 (c263 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c265 : Cut (flags t) 268288 48 := propagate (add 19 (c55 h st) (add 2 (c114 h) (add 9 (c23 h) (add 0 (c60 h st) (nil (flags t)))))) (by decide +kernel)
include hn in
private theorem c266 : Cut (flags t) 2199057471552 25972450876 := propagate (add 1 (c251 hn) (add 0 (c252 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c267 : Cut (flags t) 2199023255616 512 := propagate (add 5 (c257 h st) (add 4 (c51 h st) (add 12 (c258 h st) (add 11 (c264 h st hn) (add 18 (c265 h st) (add 33 (c256 h st) (add 34 (c255 h) (add 25 (c14 h) (add 26 (c253 h) (add 19 (c58 h st) (add 20 (c40 h) (add 27 (c254 h) (add 13 (c39 h) (add 2 (c60 h st) (add 17 (c1 h) (add 10 (c218 h) (add 3 (c61 h st) (add 0 (c266 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c268 : Cut (flags t) 2199023255616 0 := propagate (add 12 (c258 h st) (add 13 (c39 h) (add 5 (c257 h st) (add 33 (c256 h st) (add 4 (c51 h st) (add 34 (c255 h) (add 11 (c264 h st hn) (add 18 (c265 h st) (add 25 (c14 h) (add 26 (c253 h) (add 27 (c254 h) (add 19 (c58 h st) (add 20 (c40 h) (add 9 (c267 h st hn) (add 1 (c224 h) (add 17 (c231 h) (add 10 (c250 h) (add 2 (c159 h) (add 3 (c6 h) (add 0 (c62 h st) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c269 : Cut (flags t) 2199023255552 0 := propagate (add 5 (c257 h st) (add 12 (c258 h st) (add 13 (c39 h) (add 6 (c268 h st hn) (add 0 (c43 h st) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c270 : Cut (flags t) 2560 64 := propagate (add 5 (c41 h st) (add 4 (c51 h st) (add 12 (c53 h st) (add 13 (c43 h st) (add 0 (c100 h) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c271 : Cut (flags t) 4 0 := propagate (add 3 (c66 h st) (add 10 (c95 h) (add 0 (c62 h st) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c272 : Cut (flags t) 512 136060928 := propagate (add 2 (c271 h st) (add 17 (c4 h) (add 0 (c231 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c273 : Cut (flags t) 1182208 48 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 33 (c256 h st) (add 1 (c224 h) (add 12 (c53 h st) (add 19 (c159 h) (add 26 (c18 h) (add 18 (c265 h st) (add 6 (c270 h st) (add 10 (c24 h) (add 3 (c67 h st) (add 25 (c142 h) (add 0 (c241 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c274 : Cut (flags t) 2560 134217776 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 33 (c256 h st) (add 1 (c224 h) (add 12 (c53 h st) (add 19 (c159 h) (add 26 (c18 h) (add 13 (c100 h) (add 18 (c265 h st) (add 20 (c272 h st) (add 17 (c273 h st hn) (add 25 (c140 h) (add 34 (c14 h) (add 0 (c237 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c275 : Cut (flags t) 2560 48 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 1 (c224 h) (add 33 (c256 h st) (add 12 (c53 h st) (add 18 (c265 h st) (add 19 (c159 h) (add 26 (c18 h) (add 27 (c274 h st hn) (add 34 (c247 h) (add 25 (c9 h) (add 0 (c14 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h in
private theorem c276 : Cut (flags t) 201326592 262160 := propagate (add 33 (c216 h) (add 34 (c247 h) (add 25 (c9 h) (add 0 (c14 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c277 : Cut (flags t) 608 67899392 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 17 (c192 h) (add 10 (c211 h) (add 20 (c4 h) (add 3 (c67 h st) (add 13 (c152 h) (add 0 (c88 h st) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c278 : Cut (flags t) 6688 0 := propagate (add 6 (c270 h st) (add 13 (c42 h st) (add 0 (c100 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c279 : Cut (flags t) 134752768 67108880 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 5 (c275 h st hn) (add 12 (c278 h st) (add 6 (c270 h st) (add 10 (c165 h) (add 3 (c67 h st) (add 25 (c90 h st) (add 17 (c110 h) (add 20 (c166 h) (add 0 (c182 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c280 : Cut (flags t) 1583616 67108880 := propagate (add 2 (c271 h st) (add 27 (c279 h st hn) (add 5 (c275 h st hn) (add 12 (c278 h st) (add 6 (c270 h st) (add 17 (c121 h) (add 10 (c203 h) (add 3 (c67 h st) (add 0 (c91 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c281 : Cut (flags t) 666112 67108880 := propagate (add 2 (c271 h st) (add 5 (c275 h st hn) (add 12 (c278 h st) (add 6 (c270 h st) (add 10 (c203 h) (add 3 (c67 h st) (add 25 (c90 h st) (add 0 (c110 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c282 : Cut (flags t) 34089576 17382642706 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 33 (c199 hn) (add 0 (c105 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c283 : Cut (flags t) 10752 67372048 := propagate (add 6 (c270 h st) (add 5 (c275 h st hn) (add 12 (c278 h st) (add 19 (c277 h st hn) (add 17 (c281 h st hn) (add 20 (c280 h st hn) (add 27 (c279 h st hn) (add 34 (c32 h) (add 1 (c224 h) (add 25 (c8 h) (add 3 (c6 h) (add 0 (c282 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c284 : Cut (flags t) 527872 67108880 := propagate (add 2 (c271 h st) (add 1 (c224 h) (add 3 (c95 h) (add 25 (c106 h) (add 0 (c72 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c285 : Cut (flags t) 2560 67371024 := propagate (add 2 (c271 h st) (add 5 (c275 h st hn) (add 12 (c278 h st) (add 6 (c270 h st) (add 19 (c277 h st hn) (add 10 (c284 h st) (add 3 (c67 h st) (add 13 (c283 h st hn) (add 0 (c88 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st in
private theorem c286 : Cut (flags t) 67633248 134230016 := propagate (add 20 (c45 h st) (add 0 (c48 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c287 : Cut (flags t) 1575424 262160 := propagate (add 6 (c270 h st) (add 5 (c275 h st hn) (add 12 (c278 h st) (add 26 (c285 h st hn) (add 27 (c276 h) (add 13 (c286 h st) (add 34 (c32 h) (add 1 (c224 h) (add 33 (c198 h) (add 25 (c14 h) (add 17 (c138 h) (add 10 (c155 h) (add 3 (c95 h) (add 0 (c106 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c288 : Cut (flags t) 527872 262160 := propagate (add 41 (c269 h st hn) (add 20 (c287 h st hn) (add 6 (c270 h st) (add 5 (c275 h st hn) (add 12 (c278 h st) (add 26 (c285 h st hn) (add 27 (c276 h) (add 13 (c286 h st) (add 34 (c32 h) (add 1 (c224 h) (add 3 (c95 h) (add 33 (c205 h) (add 25 (c106 h) (add 0 (c14 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c289 : Cut (flags t) 67109408 5120 := propagate (add 2 (c271 h st) (add 1 (c224 h) (add 3 (c67 h st) (add 0 (c137 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c290 : Cut (flags t) 2560 262160 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 5 (c275 h st hn) (add 12 (c278 h st) (add 6 (c270 h st) (add 1 (c224 h) (add 26 (c285 h st hn) (add 27 (c276 h) (add 10 (c289 h st) (add 3 (c95 h) (add 17 (c203 h) (add 19 (c288 h st hn) (add 25 (c106 h) (add 20 (c4 h) (add 34 (c237 h) (add 33 (c14 h) (add 13 (c152 h) (add 0 (c80 h st) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c291 : Cut (flags t) 3584 16 := propagate (add 2 (c271 h st) (add 18 (c290 h st hn) (add 1 (c224 h) (add 3 (c95 h) (add 25 (c68 h st) (add 0 (c106 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c292 : Cut (flags t) 2560 16 := propagate (add 2 (c271 h st) (add 6 (c270 h st) (add 5 (c275 h st hn) (add 12 (c278 h st) (add 18 (c290 h st hn) (add 10 (c291 h st hn) (add 3 (c67 h st) (add 26 (c289 h st) (add 13 (c88 h st) (add 0 (c89 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c293 : Cut (flags t) 2560 0 := propagate (add 4 (c292 h st hn) (add 5 (c51 h st) (add 12 (c52 h st) (add 0 (c278 h st) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c294 : Cut (flags t) 2064 0 := propagate (add 5 (c51 h st) (add 6 (c41 h st) (add 12 (c52 h st) (add 13 (c42 h st) (add 0 (c127 h) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c295 : Cut (flags t) 262144 17381197312 := propagate (add 2 (c271 h st) (add 3 (c61 h st) (add 25 (c69 h st) (add 17 (c6 h) (add 20 (c75 h st) (add 0 (c103 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c296 : Cut (flags t) 262144 25836914176 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 3 (c61 h st) (add 25 (c69 h st) (add 19 (c71 h st) (add 27 (c295 h st) (add 20 (c177 h) (add 17 (c169 h) (add 0 (c2 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c297 : Cut (flags t) 101988448 25904547354 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 17 (c158 hn) (add 0 (c120 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c298 : Cut (flags t) 268320 0 := propagate (add 2 (c271 h st) (add 9 (c293 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 10 (c94 h) (add 3 (c61 h st) (add 34 (c32 h) (add 1 (c22 h) (add 33 (c28 h) (add 4 (c294 h st) (add 25 (c69 h st) (add 26 (c296 h st hn) (add 27 (c36 h) (add 19 (c26 h) (add 20 (c47 h st) (add 0 (c297 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c299 : Cut (flags t) 68163616 0 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 4 (c294 h st) (add 18 (c298 h st hn) (add 27 (c276 h) (add 33 (c28 h) (add 6 (c41 h st) (add 13 (c42 h st) (add 34 (c32 h) (add 25 (c14 h) (add 9 (c293 h st hn) (add 10 (c94 h) (add 3 (c61 h st) (add 1 (c22 h) (add 19 (c35 h) (add 17 (c140 h) (add 0 (c147 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c300 : Cut (flags t) 67115040 0 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 18 (c298 h st hn) (add 4 (c294 h st) (add 9 (c293 h st hn) (add 27 (c276 h) (add 20 (c299 h st hn) (add 19 (c3 h) (add 17 (c236 h) (add 0 (c1 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c301 : Cut (flags t) 4128 1311232 := propagate (add 2 (c271 h st) (add 6 (c41 h st) (add 13 (c42 h st) (add 19 (c3 h) (add 0 (c44 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c302 : Cut (flags t) 6176 134217728 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 9 (c293 h st hn) (add 18 (c298 h st hn) (add 20 (c301 h st) (add 19 (c35 h) (add 26 (c300 h st hn) (add 33 (c28 h) (add 34 (c32 h) (add 4 (c294 h st) (add 25 (c14 h) (add 10 (c94 h) (add 3 (c61 h st) (add 1 (c22 h) (add 17 (c6 h) (add 0 (c117 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c303 : Cut (flags t) 6176 0 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 6 (c41 h st) (add 9 (c293 h st hn) (add 13 (c42 h st) (add 18 (c298 h st hn) (add 26 (c300 h st hn) (add 20 (c301 h st) (add 19 (c35 h) (add 27 (c302 h st hn) (add 17 (c212 h) (add 0 (c0 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c304 : Cut (flags t) 1058848 67895296 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 9 (c293 h st hn) (add 17 (c0 h) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 4 (c294 h st) (add 27 (c212 h) (add 10 (c194 h) (add 3 (c61 h st) (add 25 (c79 h st) (add 0 (c7 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c305 : Cut (flags t) 8658233440 17348433432 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 1 (c208 hn) (add 0 (c209 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c306 : Cut (flags t) 1058848 34341888 := propagate (add 2 (c271 h st) (add 9 (c293 h st hn) (add 3 (c61 h st) (add 4 (c294 h st) (add 26 (c304 h st hn) (add 27 (c276 h) (add 34 (c32 h) (add 17 (c0 h) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 33 (c14 h) (add 0 (c305 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c307 : Cut (flags t) 101853280 25904813592 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 1 (c144 hn) (add 0 (c145 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c308 : Cut (flags t) 1058848 787456 := propagate (add 2 (c271 h st) (add 4 (c294 h st) (add 26 (c304 h st hn) (add 27 (c276 h) (add 34 (c32 h) (add 9 (c293 h st hn) (add 17 (c0 h) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 3 (c61 h st) (add 25 (c306 h st hn) (add 33 (c30 h) (add 0 (c307 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c309 : Cut (flags t) 1058848 786432 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 9 (c293 h st hn) (add 17 (c0 h) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 4 (c294 h st) (add 34 (c32 h) (add 26 (c304 h st hn) (add 27 (c276 h) (add 10 (c308 h st hn) (add 3 (c95 h) (add 1 (c113 h) (add 25 (c106 h) (add 33 (c14 h) (add 0 (c210 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c310 : Cut (flags t) 1050656 17180655616 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 4 (c294 h st) (add 12 (c303 h st hn) (add 9 (c293 h st hn) (add 17 (c0 h) (add 6 (c41 h st) (add 13 (c309 h st hn) (add 10 (c77 h st) (add 26 (c194 h) (add 27 (c276 h) (add 1 (c113 h) (add 3 (c76 h st) (add 25 (c106 h) (add 33 (c14 h) (add 0 (c207 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c311 : Cut (flags t) 17248160864 168571418 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 33 (c238 hn) (add 0 (c248 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c312 : Cut (flags t) 1050656 786432 := propagate (add 2 (c271 h st) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 4 (c294 h st) (add 9 (c293 h st hn) (add 17 (c0 h) (add 13 (c309 h st hn) (add 10 (c77 h st) (add 3 (c76 h st) (add 1 (c113 h) (add 26 (c194 h) (add 25 (c106 h) (add 27 (c276 h) (add 34 (c310 h st hn) (add 0 (c311 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c313 : Cut (flags t) 33557504 0 := propagate (add 4 (c294 h st) (add 3 (c95 h) (add 1 (c113 h) (add 0 (c106 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c314 : Cut (flags t) 68159520 262144 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 9 (c293 h st hn) (add 19 (c312 h st hn) (add 33 (c198 h) (add 4 (c294 h st) (add 34 (c219 h) (add 25 (c14 h) (add 10 (c313 h st) (add 3 (c61 h st) (add 12 (c303 h st hn) (add 13 (c122 h) (add 6 (c41 h st) (add 27 (c276 h) (add 17 (c138 h) (add 1 (c162 h) (add 0 (c161 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c315 : Cut (flags t) 169355360 25837311512 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 1 (c180 hn) (add 0 (c181 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c316 : Cut (flags t) 1050656 262144 := propagate (add 2 (c271 h st) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 4 (c294 h st) (add 9 (c293 h st hn) (add 19 (c312 h st hn) (add 13 (c122 h) (add 33 (c198 h) (add 34 (c219 h) (add 25 (c14 h) (add 10 (c313 h st) (add 3 (c61 h st) (add 26 (c314 h st hn) (add 27 (c92 h st) (add 17 (c176 h) (add 0 (c315 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c317 : Cut (flags t) 168437856 25838229016 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 1 (c172 hn) (add 0 (c173 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c318 : Cut (flags t) 34220128 25972446744 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 1 (c108 hn) (add 0 (c109 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c319 : Cut (flags t) 34220128 25838229016 := propagate (add 27 (c317 h st hn) (add 0 (c318 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c320 : Cut (flags t) 34220128 17248294424 := propagate (add 41 (c269 h st hn) (add 33 (c319 h st hn) (add 27 (c200 h) (add 0 (c215 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c321 : Cut (flags t) 33556512 263168 := propagate (add 2 (c271 h st) (add 9 (c293 h st hn) (add 3 (c61 h st) (add 20 (c316 h st hn) (add 19 (c3 h) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 13 (c45 h st) (add 34 (c32 h) (add 17 (c1 h) (add 4 (c294 h st) (add 26 (c138 h) (add 0 (c320 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c322 : Cut (flags t) 2080 263168 := propagate (add 2 (c271 h st) (add 9 (c293 h st hn) (add 20 (c316 h st hn) (add 19 (c3 h) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 13 (c45 h st) (add 34 (c32 h) (add 17 (c1 h) (add 4 (c294 h st) (add 3 (c61 h st) (add 25 (c321 h st hn) (add 26 (c73 h st) (add 33 (c14 h) (add 0 (c206 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c323 : Cut (flags t) 8590601312 17281847834 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 27 (c196 hn) (add 0 (c165 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c324 : Cut (flags t) 2080 262144 := propagate (add 2 (c271 h st) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 4 (c294 h st) (add 9 (c293 h st hn) (add 20 (c316 h st hn) (add 19 (c3 h) (add 13 (c45 h st) (add 17 (c1 h) (add 34 (c32 h) (add 10 (c322 h st hn) (add 3 (c95 h) (add 1 (c113 h) (add 25 (c313 h st) (add 33 (c14 h) (add 26 (c206 h) (add 0 (c323 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c325 : Cut (flags t) 527392 17246978048 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 18 (c324 h st hn) (add 20 (c5 h) (add 13 (c45 h st) (add 33 (c29 h) (add 25 (c313 h st) (add 1 (c113 h) (add 3 (c95 h) (add 4 (c294 h st) (add 9 (c293 h st hn) (add 27 (c165 h) (add 17 (c164 h) (add 0 (c96 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c326 : Cut (flags t) 527392 17179869184 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 25 (c313 h st) (add 1 (c113 h) (add 3 (c95 h) (add 18 (c324 h st hn) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 4 (c294 h st) (add 9 (c293 h st hn) (add 20 (c5 h) (add 33 (c29 h) (add 13 (c45 h st) (add 26 (c325 h st hn) (add 17 (c126 h) (add 27 (c188 h) (add 0 (c125 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c327 : Cut (flags t) 202640480 25804018202 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 13 (c190 hn) (add 0 (c189 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c328 : Cut (flags t) 67111968 17180000256 := propagate (add 2 (c271 h st) (add 19 (c326 h st hn) (add 25 (c313 h st) (add 1 (c113 h) (add 3 (c95 h) (add 18 (c324 h st hn) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 4 (c294 h st) (add 9 (c293 h st hn) (add 20 (c2 h) (add 27 (c128 h) (add 33 (c197 h) (add 0 (c327 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c329 : Cut (flags t) 68553824 25938104858 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 13 (c129 hn) (add 0 (c130 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c330 : Cut (flags t) 68160544 25769803776 := propagate (add 17 (c328 h st hn) (add 19 (c326 h st hn) (add 25 (c313 h st) (add 1 (c113 h) (add 3 (c95 h) (add 18 (c324 h st hn) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 4 (c294 h st) (add 9 (c293 h st hn) (add 27 (c191 h) (add 0 (c329 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c331 : Cut (flags t) 67111968 25904021504 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 20 (c330 h st hn) (add 17 (c328 h st hn) (add 19 (c326 h st hn) (add 25 (c313 h st) (add 1 (c113 h) (add 3 (c95 h) (add 18 (c324 h st hn) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 4 (c294 h st) (add 9 (c293 h st hn) (add 13 (c218 h) (add 0 (c124 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c332 : Cut (flags t) 201722976 25804935706 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 13 (c187 hn) (add 0 (c186 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c333 : Cut (flags t) 67111968 25769803776 := propagate (add 17 (c328 h st hn) (add 19 (c326 h st hn) (add 25 (c313 h st) (add 1 (c113 h) (add 3 (c95 h) (add 18 (c324 h st hn) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 4 (c294 h st) (add 9 (c293 h st hn) (add 20 (c330 h st hn) (add 27 (c331 h st hn) (add 0 (c332 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c334 : Cut (flags t) 67111968 17179869184 := propagate (add 41 (c269 h st hn) (add 18 (c324 h st hn) (add 17 (c328 h st hn) (add 33 (c333 h st hn) (add 27 (c216 h) (add 20 (c197 h) (add 0 (c204 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c335 : Cut (flags t) 3104 17179869184 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 18 (c324 h st hn) (add 12 (c303 h st hn) (add 9 (c293 h st hn) (add 19 (c326 h st hn) (add 26 (c334 h st hn) (add 33 (c19 h) (add 17 (c194 h) (add 20 (c197 h) (add 0 (c2 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c336 : Cut (flags t) 17179871264 0 := propagate (add 41 (c269 h st hn) (add 18 (c324 h st hn) (add 12 (c303 h st hn) (add 6 (c41 h st) (add 33 (c16 h) (add 20 (c33 h) (add 13 (c32 h) (add 19 (c45 h st) (add 26 (c19 h) (add 27 (c247 h) (add 0 (c49 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c337 : Cut (flags t) 101449728 17180917760 := propagate (add 41 (c269 h st hn) (add 27 (c139 h) (add 0 (c9 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c338 : Cut (flags t) 2080 0 := propagate (add 2 (c271 h st) (add 4 (c294 h st) (add 9 (c293 h st hn) (add 6 (c41 h st) (add 12 (c303 h st hn) (add 18 (c324 h st hn) (add 34 (c336 h st hn) (add 10 (c335 h st hn) (add 3 (c61 h st) (add 13 (c77 h st) (add 25 (c69 h st) (add 19 (c78 h st) (add 20 (c5 h) (add 26 (c71 h st) (add 0 (c337 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c339 : Cut (flags t) 168441920 25838224952 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 1 (c174 hn) (add 0 (c175 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c340 : Cut (flags t) 34224192 25838224952 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 27 (c339 h st hn) (add 1 (c109 h) (add 0 (c111 hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c341 : Cut (flags t) 168433728 25838233144 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 1 (c170 hn) (add 0 (c171 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c342 : Cut (flags t) 34216000 25838224952 := propagate (add 41 (c269 h st hn) (add 13 (c340 h st hn) (add 27 (c21 h) (add 0 (c341 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c343 : Cut (flags t) 34215936 25838224952 := propagate (add 6 (c342 h st hn) (add 13 (c43 h st) (add 0 (c46 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c344 : Cut (flags t) 2048 17180917760 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 5 (c338 h st hn) (add 33 (c256 h st) (add 4 (c294 h st) (add 12 (c53 h st) (add 18 (c265 h st) (add 25 (c14 h) (add 9 (c293 h st hn) (add 10 (c313 h st) (add 3 (c61 h st) (add 26 (c135 h) (add 19 (c18 h) (add 17 (c1 h) (add 0 (c343 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c345 : Cut (flags t) 169359424 25837307448 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 1 (c184 hn) (add 0 (c185 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c346 : Cut (flags t) 169351232 25837315640 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 1 (c178 hn) (add 0 (c179 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c347 : Cut (flags t) 169351232 25837307448 := propagate (add 13 (c345 h st hn) (add 0 (c346 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c348 : Cut (flags t) 2048 17179869184 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 4 (c294 h st) (add 5 (c338 h st hn) (add 12 (c53 h st) (add 18 (c265 h st) (add 33 (c256 h st) (add 9 (c293 h st hn) (add 25 (c14 h) (add 10 (c313 h st) (add 3 (c61 h st) (add 26 (c135 h) (add 19 (c18 h) (add 20 (c344 h st hn) (add 27 (c81 h st) (add 6 (c183 h) (add 17 (c176 h) (add 0 (c347 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c349 : Cut (flags t) 33556480 67108864 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 34 (c348 h st hn) (add 5 (c338 h st hn) (add 33 (c256 h st) (add 19 (c18 h) (add 20 (c219 h) (add 4 (c294 h st) (add 12 (c53 h st) (add 18 (c265 h st) (add 9 (c293 h st hn) (add 27 (c34 h) (add 10 (c313 h st) (add 3 (c61 h st) (add 0 (c82 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c350 : Cut (flags t) 2048 67108864 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 4 (c294 h st) (add 34 (c348 h st hn) (add 6 (c245 h) (add 13 (c32 h) (add 5 (c338 h st hn) (add 12 (c53 h st) (add 18 (c265 h st) (add 33 (c256 h st) (add 9 (c293 h st hn) (add 19 (c18 h) (add 20 (c219 h) (add 17 (c1 h) (add 25 (c349 h st hn) (add 3 (c241 h) (add 10 (c73 h st) (add 1 (c113 h) (add 27 (c218 h) (add 0 (c244 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c351 : Cut (flags t) 2048 1048576 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 4 (c294 h st) (add 5 (c338 h st hn) (add 12 (c53 h st) (add 18 (c265 h st) (add 26 (c350 h st hn) (add 27 (c276 h) (add 9 (c293 h st hn) (add 19 (c3 h) (add 17 (c1 h) (add 0 (c236 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c352 : Cut (flags t) 3072 0 := propagate (add 4 (c294 h st) (add 5 (c338 h st hn) (add 12 (c53 h st) (add 18 (c265 h st) (add 34 (c348 h st hn) (add 26 (c350 h st hn) (add 25 (c242 h) (add 27 (c276 h) (add 20 (c351 h st hn) (add 17 (c237 h) (add 3 (c241 h) (add 1 (c113 h) (add 0 (c235 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c353 : Cut (flags t) 17248163904 8758502968 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 1 (c239 hn) (add 0 (c240 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c354 : Cut (flags t) 2048 0 := propagate (add 9 (c293 h st hn) (add 4 (c294 h st) (add 5 (c338 h st hn) (add 33 (c256 h st) (add 12 (c53 h st) (add 18 (c265 h st) (add 34 (c348 h st hn) (add 13 (c32 h) (add 6 (c245 h) (add 26 (c350 h st hn) (add 27 (c276 h) (add 25 (c242 h) (add 20 (c351 h st hn) (add 19 (c219 h) (add 17 (c237 h) (add 3 (c241 h) (add 10 (c352 h st hn) (add 0 (c353 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c355 : Cut (flags t) 67108864 1064 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 33 (c256 h st) (add 4 (c51 h st) (add 25 (c135 h) (add 9 (c67 h st) (add 18 (c69 h st) (add 0 (c10 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c356 : Cut (flags t) 67108864 262176 := propagate (add 11 (c354 h st hn) (add 33 (c256 h st) (add 4 (c51 h st) (add 25 (c10 h) (add 34 (c12 h) (add 0 (c242 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c357 : Cut (flags t) 101715968 1056 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 41 (c269 h st hn) (add 27 (c9 h) (add 34 (c242 h) (add 3 (c355 h st hn) (add 9 (c61 h st) (add 1 (c224 h) (add 19 (c159 h) (add 18 (c356 h st hn) (add 33 (c256 h st) (add 4 (c51 h st) (add 17 (c120 h) (add 6 (c154 h) (add 13 (c155 h) (add 0 (c150 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c358 : Cut (flags t) 100667392 1056 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 41 (c269 h st hn) (add 3 (c355 h st hn) (add 9 (c61 h st) (add 1 (c224 h) (add 19 (c159 h) (add 18 (c356 h st hn) (add 33 (c256 h st) (add 4 (c51 h st) (add 34 (c242 h) (add 27 (c9 h) (add 20 (c357 h st hn) (add 17 (c103 h) (add 6 (c20 h) (add 13 (c21 h) (add 0 (c134 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c359 : Cut (flags t) 17247253064 8759280690 := propagate (add 41 (c269 h st hn) (add 11 (c354 h st hn) (add 2 (c271 h st) (add 17 (c234 hn) (add 0 (c232 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c360 : Cut (flags t) 67112960 1056 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 18 (c356 h st hn) (add 3 (c355 h st hn) (add 9 (c61 h st) (add 1 (c224 h) (add 33 (c256 h st) (add 4 (c51 h st) (add 19 (c159 h) (add 25 (c358 h st hn) (add 34 (c13 h) (add 20 (c33 h) (add 13 (c246 h) (add 6 (c245 h) (add 27 (c247 h) (add 0 (c359 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c361 : Cut (flags t) 262144 4144 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 19 (c56 h st) (add 0 (c114 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c362 : Cut (flags t) 67108864 1056 := propagate (add 4 (c51 h st) (add 18 (c356 h st hn) (add 12 (c360 h st hn) (add 0 (c361 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c363 : Cut (flags t) 67108864 5120 := propagate (add 11 (c354 h st hn) (add 5 (c362 h st hn) (add 9 (c65 h st) (add 0 (c289 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c364 : Cut (flags t) 67371520 1040 := propagate (add 11 (c354 h st hn) (add 2 (c271 h st) (add 5 (c362 h st hn) (add 6 (c41 h st) (add 12 (c363 h st hn) (add 13 (c42 h st) (add 27 (c36 h) (add 3 (c67 h st) (add 25 (c85 h st) (add 34 (c242 h) (add 17 (c102 h) (add 20 (c155 h) (add 19 (c133 h) (add 0 (c337 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c365 : Cut (flags t) 101449728 0 := propagate (add 34 (c242 h) (add 20 (c5 h) (add 0 (c337 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c366 : Cut (flags t) 67371008 1040 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 41 (c269 h st hn) (add 5 (c362 h st hn) (add 6 (c41 h st) (add 12 (c363 h st hn) (add 13 (c42 h st) (add 27 (c36 h) (add 1 (c22 h) (add 9 (c364 h st hn) (add 3 (c61 h st) (add 25 (c69 h st) (add 34 (c242 h) (add 17 (c101 h) (add 33 (c30 h) (add 19 (c365 h st hn) (add 20 (c47 h st) (add 0 (c153 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c367 : Cut (flags t) 16 1024 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 9 (c63 h st) (add 3 (c83 h st) (add 0 (c67 h st) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c368 : Cut (flags t) 536672 0 := propagate (add 20 (c35 h) (add 0 (c44 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c369 : Cut (flags t) 100663296 1024 := propagate (add 11 (c354 h st hn) (add 4 (c367 h st hn) (add 18 (c366 h st hn) (add 34 (c242 h) (add 33 (c30 h) (add 0 (c12 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c370 : Cut (flags t) 67108864 1024 := propagate (add 11 (c354 h st hn) (add 5 (c362 h st hn) (add 6 (c41 h st) (add 12 (c363 h st hn) (add 13 (c42 h st) (add 4 (c367 h st hn) (add 18 (c366 h st hn) (add 25 (c369 h st hn) (add 33 (c10 h) (add 34 (c11 h) (add 0 (c37 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c371 : Cut (flags t) 32 33816592 := propagate (add 11 (c354 h st hn) (add 6 (c41 h st) (add 33 (c10 h) (add 34 (c11 h) (add 12 (c193 h) (add 13 (c246 h) (add 0 (c37 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c372 : Cut (flags t) 67108864 262160 := propagate (add 11 (c354 h st hn) (add 5 (c356 h st hn) (add 25 (c371 h st hn) (add 34 (c242 h) (add 33 (c30 h) (add 0 (c12 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c373 : Cut (flags t) 100929568 0 := propagate (add 6 (c41 h st) (add 19 (c365 h st hn) (add 27 (c9 h) (add 10 (c370 h st hn) (add 13 (c42 h st) (add 20 (c47 h st) (add 17 (c120 h) (add 9 (c157 h) (add 0 (c156 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c374 : Cut (flags t) 101720064 16 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 41 (c269 h st hn) (add 18 (c372 h st hn) (add 10 (c370 h st hn) (add 3 (c95 h) (add 5 (c135 h) (add 12 (c373 h st hn) (add 6 (c41 h st) (add 19 (c365 h st hn) (add 33 (c30 h) (add 27 (c9 h) (add 34 (c242 h) (add 1 (c113 h) (add 9 (c152 h) (add 17 (c120 h) (add 0 (c151 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c375 : Cut (flags t) 100934752 25905729562 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 11 (c354 h st hn) (add 9 (c132 hn) (add 0 (c2 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c376 : Cut (flags t) 100671488 16 := propagate (add 18 (c372 h st hn) (add 10 (c370 h st hn) (add 3 (c95 h) (add 5 (c135 h) (add 12 (c373 h st hn) (add 6 (c41 h st) (add 19 (c365 h st hn) (add 33 (c30 h) (add 27 (c9 h) (add 34 (c242 h) (add 1 (c113 h) (add 20 (c374 h st hn) (add 17 (c103 h) (add 0 (c375 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c377 : Cut (flags t) 100663296 16 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 41 (c269 h st hn) (add 18 (c372 h st hn) (add 10 (c370 h st hn) (add 1 (c113 h) (add 3 (c95 h) (add 34 (c242 h) (add 5 (c135 h) (add 27 (c9 h) (add 33 (c30 h) (add 19 (c365 h st hn) (add 6 (c41 h st) (add 12 (c373 h st hn) (add 13 (c376 h st hn) (add 20 (c21 h) (add 9 (c148 h) (add 17 (c120 h) (add 0 (c149 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c378 : Cut (flags t) 67108896 4112 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 41 (c269 h st hn) (add 6 (c41 h st) (add 18 (c372 h st hn) (add 10 (c370 h st hn) (add 3 (c95 h) (add 25 (c377 h st hn) (add 9 (c68 h st) (add 1 (c113 h) (add 33 (c193 h) (add 19 (c112 h) (add 34 (c13 h) (add 20 (c33 h) (add 13 (c246 h) (add 27 (c247 h) (add 17 (c232 h) (add 0 (c233 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c379 : Cut (flags t) 1310720 33554448 := propagate (add 11 (c354 h st hn) (add 33 (c197 h) (add 34 (c33 h) (add 0 (c13 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c380 : Cut (flags t) 67108896 16 := propagate (add 18 (c372 h st hn) (add 25 (c377 h st hn) (add 20 (c379 h st hn) (add 6 (c41 h st) (add 12 (c378 h st hn) (add 13 (c42 h st) (add 27 (c36 h) (add 19 (c368 h st) (add 0 (c47 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c381 : Cut (flags t) 67108864 16 := propagate (add 10 (c370 h st hn) (add 1 (c113 h) (add 3 (c95 h) (add 18 (c372 h st hn) (add 5 (c380 h st hn) (add 12 (c235 h) (add 0 (c361 h st hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c382 : Cut (flags t) 67371008 4096 := propagate (add 11 (c354 h st hn) (add 2 (c271 h st) (add 4 (c381 h st hn) (add 5 (c51 h st) (add 10 (c370 h st hn) (add 3 (c95 h) (add 19 (c54 h st) (add 9 (c112 h) (add 25 (c25 h) (add 0 (c68 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c383 : Cut (flags t) 67633664 4096 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 41 (c269 h st hn) (add 4 (c381 h st hn) (add 5 (c51 h st) (add 33 (c27 h) (add 6 (c41 h st) (add 34 (c31 h) (add 18 (c382 h st hn) (add 25 (c15 h) (add 17 (c138 h) (add 27 (c9 h) (add 13 (c141 h) (add 10 (c370 h st hn) (add 1 (c113 h) (add 3 (c95 h) (add 20 (c115 h) (add 0 (c136 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c384 : Cut (flags t) 101196912 25904419338 := propagate (add 2 (c271 h st) (add 41 (c269 h st hn) (add 11 (c354 h st hn) (add 20 (c160 hn) (add 0 (c1 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c385 : Cut (flags t) 67633152 4096 := propagate (add 11 (c354 h st hn) (add 4 (c381 h st hn) (add 5 (c51 h st) (add 33 (c27 h) (add 6 (c41 h st) (add 34 (c31 h) (add 18 (c382 h st hn) (add 25 (c15 h) (add 27 (c9 h) (add 13 (c141 h) (add 10 (c370 h st hn) (add 1 (c113 h) (add 3 (c95 h) (add 17 (c138 h) (add 9 (c383 h st hn) (add 0 (c384 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c386 : Cut (flags t) 67108864 4096 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 41 (c269 h st hn) (add 4 (c381 h st hn) (add 5 (c51 h st) (add 6 (c41 h st) (add 34 (c31 h) (add 33 (c27 h) (add 10 (c370 h st hn) (add 1 (c113 h) (add 3 (c95 h) (add 13 (c141 h) (add 18 (c382 h st hn) (add 25 (c15 h) (add 27 (c9 h) (add 19 (c385 h st hn) (add 17 (c140 h) (add 9 (c203 h) (add 20 (c3 h) (add 0 (c143 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c387 : Cut (flags t) 67108864 262144 := propagate (add 11 (c354 h st hn) (add 4 (c381 h st hn) (add 5 (c51 h st) (add 6 (c41 h st) (add 12 (c386 h st hn) (add 13 (c42 h st) (add 27 (c36 h) (add 19 (c368 h st) (add 20 (c47 h st) (add 34 (c31 h) (add 33 (c27 h) (add 10 (c370 h st hn) (add 25 (c15 h) (add 17 (c140 h) (add 0 (c146 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c388 : Cut (flags t) 67108864 0 := propagate (add 10 (c370 h st hn) (add 4 (c381 h st hn) (add 5 (c51 h st) (add 6 (c41 h st) (add 12 (c386 h st hn) (add 13 (c42 h st) (add 27 (c36 h) (add 19 (c368 h st) (add 20 (c47 h st) (add 18 (c387 h st hn) (add 25 (c373 h st hn) (add 17 (c131 h) (add 0 (c128 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c389 : Cut (flags t) 8208 33554432 := propagate (add 11 (c354 h st hn) (add 26 (c388 h st hn) (add 5 (c51 h st) (add 6 (c41 h st) (add 34 (c31 h) (add 10 (c367 h st hn) (add 27 (c163 h) (add 0 (c93 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c390 : Cut (flags t) 1314832 134348800 := propagate (add 2 (c271 h st) (add 26 (c388 h st hn) (add 11 (c354 h st hn) (add 41 (c269 h st hn) (add 5 (c51 h st) (add 6 (c41 h st) (add 13 (c42 h st) (add 25 (c389 h st hn) (add 19 (c368 h st) (add 34 (c31 h) (add 10 (c367 h st hn) (add 1 (c113 h) (add 3 (c95 h) (add 33 (c27 h) (add 9 (c74 h st) (add 0 (c119 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c391 : Cut (flags t) 266256 134348800 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 5 (c51 h st) (add 6 (c41 h st) (add 13 (c42 h st) (add 25 (c389 h st hn) (add 19 (c368 h st) (add 34 (c31 h) (add 10 (c367 h st hn) (add 1 (c113 h) (add 3 (c95 h) (add 33 (c27 h) (add 20 (c390 h st hn) (add 9 (c2 h) (add 0 (c99 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c392 : Cut (flags t) 266256 134217728 := propagate (add 5 (c51 h st) (add 6 (c41 h st) (add 13 (c42 h st) (add 25 (c389 h st hn) (add 34 (c31 h) (add 17 (c391 h st hn) (add 20 (c120 h) (add 0 (c103 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c393 : Cut (flags t) 266256 0 := propagate (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 2 (c271 h st) (add 5 (c51 h st) (add 6 (c41 h st) (add 13 (c42 h st) (add 25 (c389 h st hn) (add 19 (c368 h st) (add 33 (c27 h) (add 10 (c367 h st hn) (add 27 (c392 h st hn) (add 20 (c177 h) (add 17 (c169 h) (add 9 (c168 h) (add 0 (c2 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c394 : Cut (flags t) 8192 17180786688 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 9 (c0 h) (add 20 (c4 h) (add 0 (c115 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c395 : Cut (flags t) 34747504 25770590730 := propagate (add 41 (c269 h st hn) (add 26 (c388 h st hn) (add 11 (c354 h st hn) (add 2 (c271 h st) (add 27 (c116 hn) (add 0 (c212 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c396 : Cut (flags t) 4112 0 := propagate (add 5 (c51 h st) (add 6 (c41 h st) (add 34 (c31 h) (add 10 (c367 h st hn) (add 1 (c113 h) (add 3 (c95 h) (add 33 (c27 h) (add 13 (c42 h st) (add 19 (c368 h st) (add 25 (c389 h st hn) (add 18 (c393 h st hn) (add 17 (c394 h st hn) (add 9 (c203 h) (add 20 (c301 h st) (add 0 (c395 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c397 : Cut (flags t) 34219120 25904288266 := propagate (add 41 (c269 h st hn) (add 26 (c388 h st hn) (add 11 (c354 h st hn) (add 2 (c271 h st) (add 20 (c123 hn) (add 0 (c107 hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c398 : Cut (flags t) 131088 0 := propagate (add 41 (c269 h st hn) (add 26 (c388 h st hn) (add 11 (c354 h st hn) (add 12 (c396 h st hn) (add 5 (c51 h st) (add 33 (c27 h) (add 19 (c19 h) (add 6 (c41 h st) (add 13 (c141 h) (add 25 (c389 h st hn) (add 18 (c57 h st) (add 10 (c367 h st hn) (add 27 (c165 h) (add 34 (c31 h) (add 1 (c113 h) (add 3 (c95 h) (add 9 (c203 h) (add 0 (c397 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c399 : Cut (flags t) 16 0 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 5 (c51 h st) (add 10 (c367 h st hn) (add 33 (c27 h) (add 6 (c41 h st) (add 3 (c95 h) (add 1 (c113 h) (add 34 (c31 h) (add 12 (c396 h st hn) (add 13 (c141 h) (add 19 (c19 h) (add 27 (c165 h) (add 25 (c389 h st hn) (add 18 (c57 h st) (add 17 (c398 h st hn) (add 20 (c121 h) (add 9 (c1 h) (add 0 (c104 hn) (nil (flags t))))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c400 : Cut (flags t) 131584 4096 := propagate (add 41 (c269 h st hn) (add 26 (c388 h st hn) (add 11 (c354 h st hn) (add 2 (c271 h st) (add 33 (c193 h) (add 5 (c17 h) (add 10 (c203 h) (add 3 (c84 h st) (add 0 (c67 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c401 : Cut (flags t) 0 266240 := propagate (add 2 (c271 h st) (add 4 (c399 h st hn) (add 11 (c354 h st hn) (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 33 (c193 h) (add 5 (c17 h) (add 6 (c41 h st) (add 19 (c19 h) (add 25 (c371 h st hn) (add 34 (c12 h) (add 13 (c246 h) (add 27 (c34 h) (add 20 (c219 h) (add 17 (c225 h) (add 9 (c400 h st hn) (add 10 (c65 h st) (add 3 (c64 h st) (add 1 (c113 h) (add 0 (c226 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c402 : Cut (flags t) 1024 4096 := propagate (add 41 (c269 h st hn) (add 11 (c354 h st hn) (add 26 (c388 h st hn) (add 2 (c271 h st) (add 33 (c193 h) (add 19 (c19 h) (add 18 (c401 h st hn) (add 9 (c112 h) (add 3 (c95 h) (add 0 (c70 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c403 : Cut (flags t) 0 8589938688 := propagate (add 2 (c271 h st) (add 11 (c354 h st hn) (add 41 (c269 h st hn) (add 26 (c388 h st hn) (add 19 (c19 h) (add 5 (c17 h) (add 18 (c401 h st hn) (add 9 (c112 h) (add 10 (c402 h st hn) (add 3 (c84 h st) (add 0 (c67 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c404 : Cut (flags t) 0 4096 := propagate (add 11 (c354 h st hn) (add 33 (c193 h) (add 0 (c403 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c405 : Cut (flags t) 786432 0 := propagate (add 12 (c404 h st hn) (add 4 (c399 h st hn) (add 2 (c271 h st) (add 5 (c114 h) (add 6 (c41 h st) (add 13 (c42 h st) (add 0 (c368 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c406 : Cut (flags t) 17213694568 8591639554 := propagate (add 12 (c404 h st hn) (add 41 (c269 h st hn) (add 26 (c388 h st hn) (add 11 (c354 h st hn) (add 4 (c399 h st hn) (add 2 (c271 h st) (add 27 (c221 hn) (add 0 (c34 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c407 : Cut (flags t) 17180131872 8589935616 := propagate (add 11 (c354 h st hn) (add 4 (c399 h st hn) (add 2 (c271 h st) (add 12 (c404 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 3 (c67 h st) (add 25 (c85 h st) (add 17 (c102 h) (add 1 (c224 h) (add 19 (c405 h st hn) (add 20 (c33 h) (add 0 (c406 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c408 : Cut (flags t) 262688 8590984192 := propagate (add 2 (c271 h st) (add 4 (c399 h st hn) (add 11 (c354 h st hn) (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 12 (c404 h st hn) (add 34 (c407 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 3 (c67 h st) (add 25 (c85 h st) (add 17 (c102 h) (add 1 (c224 h) (add 19 (c405 h st hn) (add 27 (c166 h) (add 0 (c97 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c409 : Cut (flags t) 262688 8589935616 := propagate (add 41 (c269 h st hn) (add 2 (c271 h st) (add 4 (c399 h st hn) (add 11 (c354 h st hn) (add 26 (c388 h st hn) (add 12 (c404 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 3 (c67 h st) (add 25 (c85 h st) (add 19 (c405 h st hn) (add 20 (c408 h st hn) (add 27 (c177 h) (add 0 (c86 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c410 : Cut (flags t) 262688 1024 := propagate (add 4 (c399 h st hn) (add 11 (c354 h st hn) (add 12 (c404 h st hn) (add 26 (c388 h st hn) (add 2 (c271 h st) (add 3 (c67 h st) (add 19 (c405 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 25 (c85 h st) (add 17 (c102 h) (add 33 (c409 h st hn) (add 34 (c16 h) (add 20 (c197 h) (add 27 (c50 h st) (add 0 (c166 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c411 : Cut (flags t) 0 524320 := propagate (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 33 (c256 h st) (add 0 (c18 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c412 : Cut (flags t) 33826400 25771507722 := propagate (add 41 (c269 h st hn) (add 26 (c388 h st hn) (add 12 (c404 h st hn) (add 11 (c354 h st hn) (add 4 (c399 h st hn) (add 2 (c271 h st) (add 27 (c167 hn) (add 0 (c98 hn) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c413 : Cut (flags t) 33826400 25770459146 := propagate (add 26 (c388 h st hn) (add 2 (c271 h st) (add 41 (c269 h st hn) (add 20 (c412 h st hn) (add 27 (c177 h) (add 0 (c74 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c414 : Cut (flags t) 262656 8589934592 := propagate (add 12 (c404 h st hn) (add 2 (c271 h st) (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 19 (c405 h st hn) (add 5 (c411 h st hn) (add 10 (c410 h st hn) (add 3 (c95 h) (add 25 (c68 h st) (add 17 (c203 h) (add 1 (c224 h) (add 6 (c41 h st) (add 13 (c42 h st) (add 34 (c222 h) (add 0 (c413 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c415 : Cut (flags t) 262656 0 := propagate (add 2 (c271 h st) (add 12 (c404 h st hn) (add 26 (c388 h st hn) (add 19 (c405 h st hn) (add 5 (c411 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 10 (c410 h st hn) (add 3 (c95 h) (add 25 (c68 h st) (add 33 (c414 h st hn) (add 34 (c16 h) (add 20 (c197 h) (add 27 (c214 h) (add 0 (c50 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c416 : Cut (flags t) 8590197760 0 := propagate (add 12 (c404 h st hn) (add 26 (c388 h st hn) (add 2 (c271 h st) (add 11 (c354 h st hn) (add 9 (c415 h st hn) (add 19 (c405 h st hn) (add 5 (c411 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 34 (c16 h) (add 20 (c197 h) (add 27 (c50 h st) (add 17 (c2 h) (add 25 (c163 h) (add 0 (c169 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c417 : Cut (flags t) 33816576 17180917760 := propagate (add 2 (c271 h st) (add 9 (c415 h st hn) (add 19 (c405 h st hn) (add 17 (c2 h) (add 27 (c169 h) (add 0 (c103 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c418 : Cut (flags t) 33817600 17179869184 := propagate (add 2 (c271 h st) (add 4 (c399 h st hn) (add 26 (c388 h st hn) (add 11 (c354 h st hn) (add 41 (c269 h st hn) (add 12 (c404 h st hn) (add 33 (c416 h st hn) (add 3 (c95 h) (add 19 (c405 h st hn) (add 5 (c411 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 1 (c22 h) (add 9 (c415 h st hn) (add 20 (c417 h st hn) (add 27 (c177 h) (add 17 (c120 h) (add 0 (c118 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c419 : Cut (flags t) 33817600 0 := propagate (add 2 (c271 h st) (add 9 (c415 h st hn) (add 19 (c405 h st hn) (add 34 (c418 h st hn) (add 20 (c33 h) (add 17 (c223 h) (add 0 (c2 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c420 : Cut (flags t) 263168 0 := propagate (add 2 (c271 h st) (add 4 (c399 h st hn) (add 11 (c354 h st hn) (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 12 (c404 h st hn) (add 19 (c405 h st hn) (add 5 (c411 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 1 (c22 h) (add 9 (c415 h st hn) (add 3 (c95 h) (add 33 (c416 h st hn) (add 25 (c419 h st hn) (add 20 (c379 h st hn) (add 34 (c13 h) (add 17 (c2 h) (add 27 (c243 h) (add 0 (c217 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c421 : Cut (flags t) 262144 0 := propagate (add 11 (c354 h st hn) (add 2 (c271 h st) (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 19 (c405 h st hn) (add 9 (c415 h st hn) (add 10 (c420 h st hn) (add 3 (c61 h st) (add 25 (c69 h st) (add 17 (c101 h) (add 20 (c2 h) (add 27 (c6 h) (add 33 (c197 h) (add 0 (c177 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c422 : Cut (flags t) 17179869184 524800 := propagate (add 4 (c399 h st hn) (add 18 (c421 h st hn) (add 2 (c271 h st) (add 12 (c404 h st hn) (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 17 (c0 h) (add 5 (c411 h st hn) (add 20 (c301 h st) (add 25 (c371 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 33 (c37 h) (add 0 (c230 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c423 : Cut (flags t) 0 525824 := propagate (add 2 (c271 h st) (add 4 (c399 h st hn) (add 11 (c354 h st hn) (add 18 (c421 h st hn) (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 12 (c404 h st hn) (add 34 (c422 h st hn) (add 33 (c12 h) (add 17 (c0 h) (add 5 (c411 h st hn) (add 20 (c301 h st) (add 27 (c212 h) (add 25 (c371 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 1 (c22 h) (add 3 (c61 h st) (add 0 (c201 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c424 : Cut (flags t) 0 524800 := propagate (add 2 (c271 h st) (add 4 (c399 h st hn) (add 11 (c354 h st hn) (add 18 (c421 h st hn) (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 12 (c404 h st hn) (add 5 (c411 h st hn) (add 25 (c371 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 1 (c22 h) (add 20 (c301 h st) (add 17 (c0 h) (add 27 (c212 h) (add 34 (c422 h st hn) (add 33 (c12 h) (add 10 (c423 h st hn) (add 3 (c95 h) (add 0 (c202 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c425 : Cut (flags t) 0 17180393472 := propagate (add 4 (c399 h st hn) (add 18 (c421 h st hn) (add 11 (c354 h st hn) (add 26 (c388 h st hn) (add 2 (c271 h st) (add 12 (c404 h st hn) (add 9 (c424 h st hn) (add 5 (c411 h st hn) (add 25 (c371 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 33 (c12 h) (add 17 (c394 h st hn) (add 20 (c115 h) (add 10 (c203 h) (add 27 (c50 h st) (add 3 (c67 h st) (add 0 (c213 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c426 : Cut (flags t) 0 1572864 := propagate (add 2 (c271 h st) (add 4 (c399 h st hn) (add 11 (c354 h st hn) (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 12 (c404 h st hn) (add 18 (c421 h st hn) (add 5 (c411 h st hn) (add 25 (c371 h st hn) (add 34 (c425 h st hn) (add 27 (c34 h) (add 6 (c41 h st) (add 13 (c42 h st) (add 33 (c37 h) (add 9 (c424 h st hn) (add 1 (c22 h) (add 17 (c4 h) (add 10 (c203 h) (add 3 (c67 h st) (add 0 (c220 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c427 : Cut (flags t) 0 524288 := propagate (add 2 (c271 h st) (add 4 (c399 h st hn) (add 11 (c354 h st hn) (add 18 (c421 h st hn) (add 26 (c388 h st hn) (add 41 (c269 h st hn) (add 12 (c404 h st hn) (add 5 (c411 h st hn) (add 6 (c41 h st) (add 13 (c42 h st) (add 1 (c22 h) (add 25 (c371 h st hn) (add 9 (c424 h st hn) (add 34 (c425 h st hn) (add 33 (c37 h) (add 27 (c34 h) (add 20 (c426 h st hn) (add 17 (c230 h) (add 10 (c155 h) (add 3 (c95 h) (add 0 (c229 hn) (nil (flags t))))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c428 : Cut (flags t) 96 0 := propagate (add 12 (c404 h st hn) (add 19 (c427 h st hn) (add 13 (c42 h st) (add 0 (c368 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c429 : Cut (flags t) 32 0 := propagate (add 6 (c41 h st) (add 0 (c428 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c430 : Cut (flags t) 8589934592 0 := propagate (add 5 (c429 h st hn) (add 0 (c256 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c431 : Cut (flags t) 0 33554432 := propagate (add 33 (c430 h st hn) (add 18 (c421 h st hn) (add 11 (c354 h st hn) (add 4 (c399 h st hn) (add 0 (c10 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c432 : Cut (flags t) 0 17179869184 := propagate (add 33 (c430 h st hn) (add 18 (c421 h st hn) (add 11 (c354 h st hn) (add 4 (c399 h st hn) (add 0 (c12 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c433 : Cut (flags t) 0 8192 := propagate (add 34 (c432 h st hn) (add 11 (c354 h st hn) (add 0 (c246 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c434 : Cut (flags t) 0 64 := propagate (add 34 (c432 h st hn) (add 4 (c399 h st hn) (add 0 (c245 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c435 : Cut (flags t) 134217728 0 := propagate (add 34 (c432 h st hn) (add 25 (c431 h st hn) (add 0 (c34 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c436 : Cut (flags t) 1048576 0 := propagate (add 34 (c432 h st hn) (add 19 (c427 h st hn) (add 0 (c219 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c437 : Cut (flags t) 0 131072 := propagate (add 20 (c436 h st hn) (add 18 (c421 h st hn) (add 25 (c431 h st hn) (add 34 (c432 h st hn) (add 0 (c225 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c438 : Cut (flags t) 512 0 := propagate (add 12 (c404 h st hn) (add 19 (c427 h st hn) (add 2 (c271 h st) (add 5 (c429 h st hn) (add 1 (c224 h) (add 0 (c159 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c439 : Cut (flags t) 1024 0 := propagate (add 2 (c271 h st) (add 25 (c431 h st hn) (add 4 (c399 h st hn) (add 5 (c429 h st hn) (add 11 (c354 h st hn) (add 9 (c438 h st hn) (add 18 (c421 h st hn) (add 20 (c436 h st hn) (add 26 (c388 h st hn) (add 27 (c435 h st hn) (add 33 (c430 h st hn) (add 41 (c269 h st hn) (add 34 (c432 h st hn) (add 17 (c437 h st hn) (add 19 (c427 h st hn) (add 12 (c404 h st hn) (add 13 (c433 h st hn) (add 6 (c434 h st hn) (add 3 (c95 h) (add 1 (c113 h) (add 0 (c228 hn) (nil (flags t))))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c440 : Cut (flags t) 8 0 := propagate (add 10 (c439 h st hn) (add 9 (c438 h st hn) (add 0 (c61 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c441 : Cut (flags t) 2 0 := propagate (add 3 (c440 h st hn) (add 10 (c439 h st hn) (add 6 (c434 h st hn) (add 27 (c435 h st hn) (add 20 (c436 h st hn) (add 9 (c438 h st hn) (add 13 (c433 h st hn) (add 2 (c271 h st) (add 0 (c109 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c442 : Cut (flags t) 0 0 := propagate (add 3 (c440 h st hn) (add 1 (c441 h st hn) (add 6 (c434 h st hn) (add 13 (c433 h st hn) (add 12 (c404 h st hn) (add 25 (c431 h st hn) (add 34 (c432 h st hn) (add 41 (c269 h st hn) (add 33 (c430 h st hn) (add 19 (c427 h st hn) (add 26 (c388 h st hn) (add 20 (c436 h st hn) (add 18 (c421 h st hn) (add 17 (c437 h st hn) (add 11 (c354 h st hn) (add 9 (c438 h st hn) (add 10 (c439 h st hn) (add 5 (c429 h st hn) (add 4 (c399 h st hn) (add 27 (c435 h st hn) (add 2 (c271 h st) (add 0 (c227 hn) (nil (flags t)))))))))))))))))))))))) (by decide +kernel)
include h st in
theorem cover : Canon 11 t := by
  by_contra hn
  exact c442 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K11
