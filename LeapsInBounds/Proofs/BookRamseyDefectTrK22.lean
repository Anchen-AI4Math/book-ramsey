module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K22
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 22 t) (st : Stable 22 t) (hn : ¬ Canon 22 t)
include h in
private theorem c0 : Cut (flags t) 0 7682 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c1 : Cut (flags t) 0 11778 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c2 : Cut (flags t) 0 13826 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c3 : Cut (flags t) 0 14850 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c4 : Cut (flags t) 0 15362 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c5 : Cut (flags t) 10752 0 := h.colCut 1 1 (by decide +kernel)
include h in
private theorem c6 : Cut (flags t) 12800 0 := h.colCut 1 1 (by decide +kernel)
include h in
private theorem c7 : Cut (flags t) 14336 0 := h.colCut 1 1 (by decide +kernel)
include h in
private theorem c8 : Cut (flags t) 0 1704452 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c9 : Cut (flags t) 0 1835524 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c10 : Cut (flags t) 0 1966592 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c11 : Cut (flags t) 786944 0 := h.colCut 2 1 (by decide +kernel)
include h in
private theorem c12 : Cut (flags t) 1311232 0 := h.colCut 2 1 (by decide +kernel)
include h in
private theorem c13 : Cut (flags t) 1835008 0 := h.colCut 2 1 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 0 100795400 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 0 201458696 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 235013120 0 := h.colCut 3 1 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 234881024 0 := h.colCut 3 2 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 0 8623753232 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 0 17213687824 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 0 25770067984 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 0 25803360272 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 0 25803620368 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 0 25803622400 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 8590198784 0 := h.colCut 4 1 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 17180133376 0 := h.colCut 4 1 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 0 8657571872 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 0 2207613718560 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 0 2207680303136 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 0 2207680823328 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c30 : Cut (flags t) 0 2207680827392 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c31 : Cut (flags t) 2199023783936 0 := h.colCut 5 1 (by decide +kernel)
include h in
private theorem c32 : Cut (flags t) 0 17315143744 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 0 2216338391104 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c34 : Cut (flags t) 0 2216338399232 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c35 : Cut (flags t) 17180925952 0 := h.colCut 6 1 (by decide +kernel)
include h in
private theorem c36 : Cut (flags t) 786484 0 := h.pairCut 0 2 (by decide +kernel)
include h in
private theorem c37 : Cut (flags t) 132608 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c38 : Cut (flags t) 264704 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c39 : Cut (flags t) 528896 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c40 : Cut (flags t) 1057280 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c41 : Cut (flags t) 33950720 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c42 : Cut (flags t) 8589934640 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c43 : Cut (flags t) 8590721024 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c44 : Cut (flags t) 8690597888 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c45 : Cut (flags t) 17179869264 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c46 : Cut (flags t) 17179879424 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c47 : Cut (flags t) 17181179904 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c48 : Cut (flags t) 17347641344 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c49 : Cut (flags t) 1585248 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c50 : Cut (flags t) 201338976 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c51 : Cut (flags t) 2199023255648 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c52 : Cut (flags t) 2199023267840 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c53 : Cut (flags t) 32 64 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c54 : Cut (flags t) 4192 8192 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c55 : Cut (flags t) 4096 8288 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c56 : Cut (flags t) 536672 1048576 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c57 : Cut (flags t) 524384 1060864 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c58 : Cut (flags t) 67121248 135790592 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c59 : Cut (flags t) 8791261280 17181454336 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c60 : Cut (flags t) 16 32 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c61 : Cut (flags t) 2096 4096 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c62 : Cut (flags t) 2048 4144 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c63 : Cut (flags t) 262192 530432 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c64 : Cut (flags t) 34340864 67115056 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c65 : Cut (flags t) 2 4 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c66 : Cut (flags t) 1024 131078 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c67 : Cut (flags t) 3072 262150 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c68 : Cut (flags t) 2048 393222 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c69 : Cut (flags t) 5120 786438 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c70 : Cut (flags t) 4096 917510 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c71 : Cut (flags t) 13312 1310726 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c72 : Cut (flags t) 8590599264 17382512646 := symCut h.toModel st (![0,2,1,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h in
private theorem c73 : Cut (flags t) 120 0 := h.momentCut {3,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c74 : Cut (flags t) 797804 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c75 : Cut (flags t) 112 234881024 := h.momentCut {4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c76 : Cut (flags t) 10240 167773184 := h.momentCut {1,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c77 : Cut (flags t) 264192 22 := h.momentCut {1,2,4} {1} (1) (by decide +kernel)
include h in
private theorem c78 : Cut (flags t) 928868 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c79 : Cut (flags t) 116 0 := h.momentCut {2,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c80 : Cut (flags t) 12288 201327616 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c81 : Cut (flags t) 33829988 2224996092442 := reject hn (by decide +kernel)
include h in
private theorem c82 : Cut (flags t) 33829996 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c83 : Cut (flags t) 33948672 0 := h.momentCut {1,2,3,4} ∅ (1) (by decide +kernel)
include h in
private theorem c84 : Cut (flags t) 524324 8590196752 := h.momentCut {0,2,5} {0} (1) (by decide +kernel)
include hn in
private theorem c85 : Cut (flags t) 34218608 2224995703822 := reject hn (by decide +kernel)
include hn in
private theorem c86 : Cut (flags t) 34219120 2224995703310 := reject hn (by decide +kernel)
include hn in
private theorem c87 : Cut (flags t) 34220128 2224995702302 := reject hn (by decide +kernel)
include hn in
private theorem c88 : Cut (flags t) 34220136 2224995702294 := reject hn (by decide +kernel)
include h in
private theorem c89 : Cut (flags t) 524324 67239944 := h.momentCut {0,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c90 : Cut (flags t) 34350188 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c91 : Cut (flags t) 524332 5634 := h.momentCut {0,2,3,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c92 : Cut (flags t) 34354244 2224995568186 := reject hn (by decide +kernel)
include h in
private theorem c93 : Cut (flags t) 34354252 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c94 : Cut (flags t) 34482276 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c95 : Cut (flags t) 1572864 201457664 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c96 : Cut (flags t) 6144 50 := h.momentCut {1,4,5} {1} (1) (by decide +kernel)
include hn in
private theorem c97 : Cut (flags t) 35267696 2224994654734 := reject hn (by decide +kernel)
include hn in
private theorem c98 : Cut (flags t) 35268704 2224994653726 := reject hn (by decide +kernel)
include hn in
private theorem c99 : Cut (flags t) 35268712 2224994653718 := reject hn (by decide +kernel)
include hn in
private theorem c100 : Cut (flags t) 67382372 2224962540058 := reject hn (by decide +kernel)
include h in
private theorem c101 : Cut (flags t) 67382380 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c102 : Cut (flags t) 67513444 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c103 : Cut (flags t) 67906660 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c104 : Cut (flags t) 68026368 0 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c105 : Cut (flags t) 1310720 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c106 : Cut (flags t) 68563056 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c107 : Cut (flags t) 100663296 7168 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c108 : Cut (flags t) 100804708 2224929117722 := reject hn (by decide +kernel)
include hn in
private theorem c109 : Cut (flags t) 100934756 2224928987674 := reject hn (by decide +kernel)
include h in
private theorem c110 : Cut (flags t) 100934764 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c111 : Cut (flags t) 100935780 2224928986650 := reject hn (by decide +kernel)
include h in
private theorem c112 : Cut (flags t) 67108904 5122 := h.momentCut {0,3,5} {2} (1) (by decide +kernel)
include h in
private theorem c113 : Cut (flags t) 33565696 0 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c114 : Cut (flags t) 100663296 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c115 : Cut (flags t) 100937804 2224928984626 := reject hn (by decide +kernel)
include h in
private theorem c116 : Cut (flags t) 100938828 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c117 : Cut (flags t) 101056512 0 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c118 : Cut (flags t) 101318656 0 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c119 : Cut (flags t) 101449728 2216338391040 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c120 : Cut (flags t) 516 0 := h.momentCut {0,1,2} {0} (1) (by decide +kernel)
include h in
private theorem c121 : Cut (flags t) 100666368 0 := h.momentCut {1,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c122 : Cut (flags t) 1056836 0 := h.momentCut {0,1,2,6} ∅ (1) (by decide +kernel)
include h in
private theorem c123 : Cut (flags t) 2560 22 := h.momentCut {1,2,4} {1} (1) (by decide +kernel)
include h in
private theorem c124 : Cut (flags t) 100795392 0 := h.momentCut {1,2,3,4,5,6} ∅ (2) (by decide +kernel)
include hn in
private theorem c125 : Cut (flags t) 101853280 2224928069150 := reject hn (by decide +kernel)
include hn in
private theorem c126 : Cut (flags t) 101855344 2224928067086 := reject hn (by decide +kernel)
include h in
private theorem c127 : Cut (flags t) 6 0 := h.momentCut {0,1,2} {0} (1) (by decide +kernel)
include h in
private theorem c128 : Cut (flags t) 101979212 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c129 : Cut (flags t) 1056768 134349824 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c130 : Cut (flags t) 101987340 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c131 : Cut (flags t) 134623344 2224895299086 := reject hn (by decide +kernel)
include h in
private theorem c132 : Cut (flags t) 134358016 0 := h.momentCut {1,2,3,6} ∅ (1) (by decide +kernel)
include h in
private theorem c133 : Cut (flags t) 135145572 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c134 : Cut (flags t) 135671920 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c135 : Cut (flags t) 168046692 2224861875738 := reject hn (by decide +kernel)
include hn in
private theorem c136 : Cut (flags t) 168046700 2224861875730 := reject hn (by decide +kernel)
include h in
private theorem c137 : Cut (flags t) 134231040 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c138 : Cut (flags t) 168165376 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c139 : Cut (flags t) 167772160 1441792 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include hn in
private theorem c140 : Cut (flags t) 168436336 2224861486094 := reject hn (by decide +kernel)
include h in
private theorem c141 : Cut (flags t) 167782400 2207680303104 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c142 : Cut (flags t) 168563780 2224861358650 := reject hn (by decide +kernel)
include h in
private theorem c143 : Cut (flags t) 168563788 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c144 : Cut (flags t) 528384 67240960 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c145 : Cut (flags t) 168951808 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c146 : Cut (flags t) 169082880 2207680823296 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c147 : Cut (flags t) 201326592 1703936 := h.momentCut {3,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c148 : Cut (flags t) 201722980 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c149 : Cut (flags t) 201730148 2224828192282 := reject hn (by decide +kernel)
include h in
private theorem c150 : Cut (flags t) 202123364 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c151 : Cut (flags t) 1048676 12802 := h.momentCut {0,2,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c152 : Cut (flags t) 8589944832 0 := h.momentCut {1,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c153 : Cut (flags t) 8590196736 100794368 := h.momentCut {2,4,5} {1} (1) (by decide +kernel)
include h in
private theorem c154 : Cut (flags t) 262656 22 := h.momentCut {1,2,4} {1} (1) (by decide +kernel)
include h in
private theorem c155 : Cut (flags t) 132096 67637248 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c156 : Cut (flags t) 8589934592 48 := h.momentCut {4,5} {1,2} (1) (by decide +kernel)
include h in
private theorem c157 : Cut (flags t) 8623489024 7168 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c158 : Cut (flags t) 8623760484 2216406161946 := reject hn (by decide +kernel)
include h in
private theorem c159 : Cut (flags t) 8623751212 2216338391040 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c160 : Cut (flags t) 8590458916 6658 := h.momentCut {0,2,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c161 : Cut (flags t) 8625202272 0 := h.weightCut 1 (by decide +kernel)
include hn in
private theorem c162 : Cut (flags t) 8657314916 2216372607514 := reject hn (by decide +kernel)
include h in
private theorem c163 : Cut (flags t) 1032 33556496 := h.momentCut {0,1,3} {0} (1) (by decide +kernel)
include h in
private theorem c164 : Cut (flags t) 8657436672 2216338391040 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c165 : Cut (flags t) 8658494560 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c166 : Cut (flags t) 8589946880 0 := h.momentCut {1,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c167 : Cut (flags t) 8757706752 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c168 : Cut (flags t) 17179881472 0 := h.momentCut {1,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c169 : Cut (flags t) 17180655616 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c170 : Cut (flags t) 17213423616 1441792 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c171 : Cut (flags t) 528384 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c172 : Cut (flags t) 132096 135274496 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include hn in
private theorem c173 : Cut (flags t) 17214087776 2207815834654 := reject hn (by decide +kernel)
include hn in
private theorem c174 : Cut (flags t) 17214087784 2207815834646 := reject hn (by decide +kernel)
include h in
private theorem c175 : Cut (flags t) 17213432832 2207680303104 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c176 : Cut (flags t) 17215132740 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c177 : Cut (flags t) 17180131328 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include hn in
private theorem c178 : Cut (flags t) 17247380576 2207782541854 := reject hn (by decide +kernel)
include hn in
private theorem c179 : Cut (flags t) 17247380580 2207782541850 := reject hn (by decide +kernel)
include h in
private theorem c180 : Cut (flags t) 17280532480 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c181 : Cut (flags t) 17381195776 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c182 : Cut (flags t) 25769803776 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include hn in
private theorem c183 : Cut (flags t) 2199057077316 25972845114 := reject hn (by decide +kernel)
include h in
private theorem c184 : Cut (flags t) 12 67633184 := h.momentCut {0,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c185 : Cut (flags t) 2199024566272 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c186 : Cut (flags t) 2199123918848 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c187 : Cut (flags t) 2199191027712 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c188 : Cut (flags t) 2216203124736 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include h st in
private theorem c189 : Cut (flags t) 8589934608 0 := propagate (add 5 (c42 h) (add 0 (c60 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c190 : Cut (flags t) 2199023255584 0 := propagate (add 6 (c51 h) (add 0 (c53 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c191 : Cut (flags t) 2048 96 := propagate (add 4 (c60 h st) (add 12 (c62 h st) (add 13 (c7 h) (add 0 (c55 h st) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c192 : Cut (flags t) 2199023255552 64 := propagate (add 5 (c190 h st) (add 4 (c60 h st) (add 33 (c156 h) (add 34 (c188 h) (add 11 (c191 h st) (add 18 (c20 h) (add 25 (c21 h) (add 20 (c185 h) (add 26 (c186 h) (add 27 (c187 h) (add 13 (c32 h) (add 12 (c52 h) (add 19 (c26 h) (add 0 (c64 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c193 : Cut (flags t) 2199056809984 4096 := propagate (add 26 (c186 h) (add 5 (c190 h st) (add 4 (c60 h st) (add 33 (c156 h) (add 34 (c188 h) (add 19 (c26 h) (add 11 (c62 h st) (add 18 (c64 h st) (add 0 (c20 h) (nil (flags t))))))))))) (by decide +kernel)
include h st in
private theorem c194 : Cut (flags t) 2 0 := propagate (add 2 (c65 h st) (add 0 (c127 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c195 : Cut (flags t) 262656 16 := propagate (add 1 (c194 h st) (add 2 (c120 h) (add 0 (c154 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c196 : Cut (flags t) 2199057077316 25972845104 := propagate (add 1 (c194 h st) (add 3 (c183 hn) (add 0 (c184 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c197 : Cut (flags t) 2199056809984 0 := propagate (add 1 (c194 h st) (add 6 (c192 h st) (add 5 (c190 h st) (add 4 (c60 h st) (add 33 (c156 h) (add 34 (c188 h) (add 26 (c186 h) (add 27 (c187 h) (add 12 (c193 h st) (add 19 (c31 h) (add 13 (c52 h) (add 11 (c96 h) (add 18 (c20 h) (add 20 (c185 h) (add 9 (c195 h st) (add 10 (c1 h) (add 17 (c83 h) (add 2 (c66 h st) (add 0 (c196 h st hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c198 : Cut (flags t) 2048 48 := propagate (add 1 (c194 h st) (add 12 (c62 h st) (add 0 (c96 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c199 : Cut (flags t) 2199023255552 0 := propagate (add 34 (c188 h) (add 5 (c190 h st) (add 4 (c60 h st) (add 33 (c156 h) (add 25 (c197 h st hn) (add 11 (c21 h) (add 0 (c198 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c200 : Cut (flags t) 168563780 25838103088 := propagate (add 41 (c199 h st hn) (add 1 (c194 h st) (add 3 (c142 hn) (add 0 (c143 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c201 : Cut (flags t) 4096 17246986272 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 4 (c60 h st) (add 11 (c198 h st) (add 33 (c156 h) (add 18 (c20 h) (add 9 (c195 h st) (add 10 (c1 h) (add 25 (c21 h) (add 17 (c83 h) (add 2 (c66 h st) (add 6 (c55 h st) (add 19 (c29 h) (add 20 (c13 h) (add 27 (c34 h) (add 0 (c200 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c202 : Cut (flags t) 4096 17179877408 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 4 (c60 h st) (add 33 (c156 h) (add 11 (c198 h st) (add 18 (c20 h) (add 9 (c195 h st) (add 25 (c21 h) (add 6 (c55 h st) (add 10 (c1 h) (add 17 (c83 h) (add 2 (c66 h st) (add 26 (c201 h st hn) (add 3 (c114 h) (add 27 (c17 h) (add 20 (c128 h) (add 0 (c34 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c203 : Cut (flags t) 67113984 17179869216 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 4 (c60 h st) (add 33 (c156 h) (add 11 (c198 h st) (add 18 (c20 h) (add 25 (c21 h) (add 17 (c83 h) (add 2 (c66 h st) (add 13 (c202 h st hn) (add 27 (c137 h) (add 3 (c114 h) (add 6 (c116 h) (add 20 (c130 h) (add 0 (c33 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c204 : Cut (flags t) 34354244 25972312624 := propagate (add 41 (c199 h st hn) (add 1 (c194 h st) (add 3 (c92 hn) (add 0 (c93 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c205 : Cut (flags t) 5120 17179869216 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 13 (c202 h st hn) (add 4 (c60 h st) (add 33 (c156 h) (add 11 (c198 h st) (add 18 (c20 h) (add 9 (c195 h st) (add 25 (c21 h) (add 17 (c83 h) (add 27 (c137 h) (add 2 (c66 h st) (add 26 (c203 h st hn) (add 19 (c29 h) (add 20 (c13 h) (add 6 (c33 h) (add 0 (c204 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c206 : Cut (flags t) 4096 17246978080 := propagate (add 41 (c199 h st hn) (add 10 (c205 h st hn) (add 13 (c202 h st hn) (add 4 (c60 h st) (add 33 (c156 h) (add 11 (c198 h st) (add 25 (c21 h) (add 18 (c20 h) (add 19 (c29 h) (add 27 (c80 h) (add 17 (c144 h) (add 0 (c138 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c207 : Cut (flags t) 100937800 25905729072 := propagate (add 41 (c199 h st hn) (add 1 (c194 h st) (add 2 (c115 hn) (add 0 (c8 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c208 : Cut (flags t) 4096 17179869216 := propagate (add 41 (c199 h st hn) (add 4 (c60 h st) (add 11 (c198 h st) (add 33 (c156 h) (add 18 (c20 h) (add 25 (c21 h) (add 9 (c195 h st) (add 13 (c202 h st hn) (add 10 (c205 h st hn) (add 26 (c206 h st hn) (add 3 (c114 h) (add 17 (c117 h) (add 27 (c17 h) (add 20 (c129 h) (add 6 (c33 h) (add 19 (c119 h) (add 0 (c207 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c209 : Cut (flags t) 266240 32 := propagate (add 41 (c199 h st hn) (add 1 (c194 h st) (add 34 (c208 h st hn) (add 13 (c168 h) (add 4 (c60 h st) (add 11 (c198 h st) (add 33 (c156 h) (add 20 (c47 h) (add 19 (c169 h) (add 9 (c195 h st) (add 26 (c29 h) (add 10 (c1 h) (add 25 (c180 h) (add 27 (c181 h) (add 17 (c172 h) (add 0 (c177 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h in
private theorem c210 : Cut (flags t) 17213947904 393216 := propagate (add 26 (c180 h) (add 27 (c48 h) (add 20 (c170 h) (add 0 (c95 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c211 : Cut (flags t) 4096 32 := propagate (add 41 (c199 h st hn) (add 1 (c194 h st) (add 4 (c60 h st) (add 11 (c198 h st) (add 33 (c156 h) (add 34 (c208 h st hn) (add 13 (c168 h) (add 6 (c55 h st) (add 18 (c209 h st hn) (add 25 (c18 h) (add 27 (c48 h) (add 26 (c180 h) (add 19 (c29 h) (add 9 (c39 h) (add 2 (c171 h) (add 10 (c1 h) (add 17 (c210 h) (add 20 (c172 h) (add 0 (c176 h) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c212 : Cut (flags t) 17179869184 32 := propagate (add 41 (c199 h st hn) (add 4 (c60 h st) (add 33 (c156 h) (add 12 (c211 h st hn) (add 26 (c28 h) (add 19 (c27 h) (add 11 (c198 h st) (add 18 (c169 h) (add 25 (c180 h) (add 0 (c18 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c213 : Cut (flags t) 0 48 := propagate (add 41 (c199 h st hn) (add 33 (c156 h) (add 11 (c198 h st) (add 12 (c211 h st hn) (add 19 (c27 h) (add 26 (c28 h) (add 34 (c212 h st hn) (add 18 (c20 h) (add 25 (c21 h) (add 20 (c13 h) (add 27 (c17 h) (add 0 (c119 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c214 : Cut (flags t) 0 32 := propagate (add 4 (c60 h st) (add 0 (c213 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c215 : Cut (flags t) 0 64 := propagate (add 5 (c214 h st hn) (add 0 (c53 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c216 : Cut (flags t) 101449728 17179869184 := propagate (add 41 (c199 h st hn) (add 27 (c17 h) (add 20 (c13 h) (add 0 (c119 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c217 : Cut (flags t) 100934660 25905732112 := propagate (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 41 (c199 h st hn) (add 1 (c194 h st) (add 3 (c109 hn) (add 0 (c110 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c218 : Cut (flags t) 100925440 17180919824 := propagate (add 6 (c215 h st hn) (add 41 (c199 h st hn) (add 5 (c214 h st hn) (add 17 (c117 h) (add 19 (c216 h st hn) (add 9 (c195 h st) (add 2 (c8 h) (add 27 (c17 h) (add 13 (c34 h) (add 12 (c58 h st) (add 33 (c44 h) (add 10 (c107 h) (add 0 (c217 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c219 : Cut (flags t) 100925440 17180917776 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 19 (c216 h st hn) (add 27 (c17 h) (add 13 (c34 h) (add 12 (c58 h st) (add 17 (c117 h) (add 33 (c44 h) (add 9 (c195 h st) (add 2 (c8 h) (add 11 (c218 h st hn) (add 10 (c121 h) (add 3 (c112 h) (add 0 (c111 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c220 : Cut (flags t) 100925440 17180917760 := propagate (add 41 (c199 h st hn) (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 19 (c216 h st hn) (add 27 (c17 h) (add 13 (c34 h) (add 12 (c58 h st) (add 4 (c219 h st hn) (add 11 (c61 h st) (add 0 (c63 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c221 : Cut (flags t) 0 9728 := propagate (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 1 (c194 h st) (add 12 (c2 h) (add 0 (c54 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c222 : Cut (flags t) 1048576 134350336 := propagate (add 13 (c129 h) (add 0 (c221 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c223 : Cut (flags t) 0 10752 := propagate (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 1 (c194 h st) (add 12 (c3 h) (add 0 (c54 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c224 : Cut (flags t) 100925440 17179869184 := propagate (add 1 (c194 h st) (add 6 (c215 h st hn) (add 17 (c117 h) (add 27 (c17 h) (add 20 (c220 h st hn) (add 9 (c12 h) (add 10 (c222 h st hn) (add 11 (c121 h) (add 2 (c66 h st) (add 13 (c122 h) (add 0 (c223 h st hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c225 : Cut (flags t) 33816576 67117568 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 12 (c54 h st) (add 10 (c221 h st hn) (add 11 (c223 h st hn) (add 17 (c41 h) (add 2 (c66 h st) (add 33 (c24 h) (add 20 (c151 h) (add 19 (c30 h) (add 0 (c57 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c226 : Cut (flags t) 33816576 67117056 := propagate (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 12 (c54 h st) (add 9 (c225 h st hn) (add 11 (c38 h) (add 19 (c11 h) (add 4 (c195 h st) (add 0 (c63 h st) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c227 : Cut (flags t) 270848 0 := propagate (add 5 (c214 h st hn) (add 11 (c5 h) (add 12 (c6 h) (add 19 (c11 h) (add 4 (c195 h st) (add 0 (c63 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c228 : Cut (flags t) 33816576 17180399616 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 26 (c224 h st hn) (add 13 (c226 h st hn) (add 9 (c227 h st hn) (add 10 (c0 h) (add 17 (c83 h) (add 2 (c66 h st) (add 20 (c122 h) (add 4 (c79 h) (add 33 (c30 h) (add 27 (c167 h) (add 3 (c159 h) (add 0 (c158 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c229 : Cut (flags t) 33816576 17179875328 := propagate (add 1 (c194 h st) (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 26 (c224 h st hn) (add 13 (c226 h st hn) (add 9 (c227 h st hn) (add 10 (c0 h) (add 17 (c83 h) (add 2 (c66 h st) (add 19 (c228 h st hn) (add 3 (c89 h) (add 0 (c90 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c230 : Cut (flags t) 798720 0 := propagate (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 20 (c13 h) (add 0 (c56 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c231 : Cut (flags t) 33817600 17180919808 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 26 (c224 h st hn) (add 13 (c226 h st hn) (add 12 (c229 h st hn) (add 19 (c230 h st hn) (add 33 (c166 h) (add 9 (c227 h st hn) (add 17 (c83 h) (add 27 (c137 h) (add 2 (c66 h st) (add 4 (c79 h) (add 3 (c82 h) (add 0 (c81 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c232 : Cut (flags t) 168046596 25838620176 := propagate (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 41 (c199 h st hn) (add 1 (c194 h st) (add 3 (c136 hn) (add 0 (c135 hn) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c233 : Cut (flags t) 33816576 17180919808 := propagate (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 26 (c224 h st hn) (add 13 (c226 h st hn) (add 12 (c229 h st hn) (add 19 (c230 h st hn) (add 33 (c166 h) (add 9 (c227 h st hn) (add 10 (c231 h st hn) (add 27 (c80 h) (add 17 (c138 h) (add 2 (c8 h) (add 4 (c79 h) (add 0 (c232 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c234 : Cut (flags t) 33816576 17179871232 := propagate (add 41 (c199 h st hn) (add 6 (c215 h st hn) (add 1 (c194 h st) (add 26 (c224 h st hn) (add 13 (c226 h st hn) (add 12 (c229 h st hn) (add 33 (c166 h) (add 19 (c230 h st hn) (add 20 (c233 h st hn) (add 27 (c146 h) (add 2 (c122 h) (add 10 (c80 h) (add 17 (c66 h st) (add 0 (c83 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c235 : Cut (flags t) 33816576 17179869184 := propagate (add 5 (c214 h st hn) (add 1 (c194 h st) (add 6 (c215 h st hn) (add 41 (c199 h st hn) (add 26 (c224 h st hn) (add 13 (c226 h st hn) (add 9 (c227 h st hn) (add 11 (c234 h st hn) (add 33 (c24 h) (add 12 (c7 h) (add 4 (c61 h st) (add 2 (c77 h) (add 10 (c113 h) (add 19 (c30 h) (add 17 (c94 h) (add 3 (c89 h) (add 0 (c91 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c236 : Cut (flags t) 272384 100664320 := propagate (add 41 (c199 h st hn) (add 1 (c194 h st) (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 33 (c24 h) (add 12 (c7 h) (add 19 (c30 h) (add 4 (c61 h st) (add 2 (c77 h) (add 9 (c227 h st hn) (add 27 (c76 h) (add 3 (c91 h) (add 17 (c133 h) (add 0 (c89 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c237 : Cut (flags t) 272384 100663296 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 12 (c7 h) (add 4 (c61 h st) (add 2 (c77 h) (add 33 (c24 h) (add 19 (c30 h) (add 10 (c236 h st hn) (add 3 (c74 h) (add 17 (c78 h) (add 0 (c89 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c238 : Cut (flags t) 796672 33554432 := propagate (add 1 (c194 h st) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 26 (c237 h st hn) (add 12 (c7 h) (add 4 (c61 h st) (add 2 (c77 h) (add 27 (c150 h) (add 10 (c103 h) (add 0 (c76 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c239 : Cut (flags t) 272384 17179870208 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 25 (c235 h st hn) (add 19 (c238 h st hn) (add 26 (c237 h st hn) (add 12 (c7 h) (add 4 (c61 h st) (add 2 (c77 h) (add 20 (c122 h) (add 33 (c24 h) (add 9 (c227 h st hn) (add 27 (c76 h) (add 3 (c112 h) (add 17 (c147 h) (add 0 (c149 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c240 : Cut (flags t) 67382276 25805066776 := propagate (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 41 (c199 h st hn) (add 1 (c194 h st) (add 27 (c100 hn) (add 0 (c147 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c241 : Cut (flags t) 272384 17179869184 := propagate (add 1 (c194 h st) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 9 (c227 h st hn) (add 25 (c235 h st hn) (add 33 (c24 h) (add 12 (c7 h) (add 4 (c61 h st) (add 2 (c77 h) (add 20 (c122 h) (add 26 (c237 h st hn) (add 19 (c238 h st hn) (add 10 (c239 h st hn) (add 3 (c101 h) (add 17 (c102 h) (add 0 (c240 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c242 : Cut (flags t) 67380228 17180524544 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 11 (c241 h st hn) (add 25 (c235 h st hn) (add 4 (c79 h) (add 33 (c21 h) (add 12 (c166 h) (add 3 (c163 h) (add 20 (c122 h) (add 9 (c227 h st hn) (add 27 (c147 h) (add 0 (c162 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c243 : Cut (flags t) 67380228 17180393472 := propagate (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 41 (c199 h st hn) (add 11 (c241 h st hn) (add 25 (c235 h st hn) (add 4 (c79 h) (add 20 (c122 h) (add 33 (c21 h) (add 17 (c242 h st hn) (add 27 (c164 h) (add 0 (c132 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c244 : Cut (flags t) 8657445888 17179869184 := propagate (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 41 (c199 h st hn) (add 27 (c132 h) (add 20 (c165 h) (add 0 (c164 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c245 : Cut (flags t) 67380224 17180393472 := propagate (add 1 (c194 h st) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 11 (c241 h st hn) (add 25 (c235 h st hn) (add 2 (c243 h st hn) (add 17 (c66 h st) (add 27 (c132 h) (add 33 (c244 h st hn) (add 4 (c21 h) (add 12 (c63 h st) (add 20 (c58 h st) (add 0 (c106 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c246 : Cut (flags t) 67379200 17180393472 := propagate (add 1 (c194 h st) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 11 (c241 h st hn) (add 9 (c227 h st hn) (add 25 (c235 h st hn) (add 10 (c245 h st hn) (add 12 (c0 h) (add 33 (c166 h) (add 27 (c50 h) (add 20 (c58 h st) (add 4 (c21 h) (add 17 (c105 h) (add 0 (c106 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c247 : Cut (flags t) 67379200 17179869184 := propagate (add 5 (c214 h st hn) (add 1 (c194 h st) (add 11 (c241 h st hn) (add 9 (c227 h st hn) (add 25 (c235 h st hn) (add 19 (c246 h st hn) (add 33 (c43 h) (add 17 (c104 h) (add 12 (c230 h st hn) (add 4 (c21 h) (add 10 (c0 h) (add 2 (c36 h) (add 0 (c66 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c248 : Cut (flags t) 271360 17180000256 := propagate (add 1 (c194 h st) (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 26 (c247 h st hn) (add 11 (c241 h st hn) (add 25 (c235 h st hn) (add 33 (c153 h) (add 2 (c66 h st) (add 4 (c21 h) (add 0 (c79 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c249 : Cut (flags t) 271360 17179869184 := propagate (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 26 (c247 h st hn) (add 11 (c241 h st hn) (add 25 (c235 h st hn) (add 17 (c248 h st hn) (add 27 (c132 h) (add 4 (c75 h) (add 33 (c21 h) (add 19 (c43 h) (add 12 (c166 h) (add 0 (c155 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c250 : Cut (flags t) 134623248 25870994956 := propagate (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 41 (c199 h st hn) (add 1 (c194 h st) (add 20 (c131 hn) (add 0 (c134 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c251 : Cut (flags t) 270336 17179869184 := propagate (add 1 (c194 h st) (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 25 (c235 h st hn) (add 9 (c227 h st hn) (add 11 (c241 h st hn) (add 26 (c247 h st hn) (add 10 (c249 h st hn) (add 12 (c0 h) (add 33 (c166 h) (add 19 (c230 h st hn) (add 27 (c80 h) (add 4 (c21 h) (add 3 (c73 h) (add 2 (c79 h) (add 17 (c14 h) (add 0 (c250 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c252 : Cut (flags t) 262144 9216 := propagate (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 1 (c194 h st) (add 12 (c54 h st) (add 9 (c221 h st hn) (add 11 (c4 h) (add 0 (c38 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c253 : Cut (flags t) 264192 67117056 := propagate (add 41 (c199 h st hn) (add 1 (c194 h st) (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 12 (c54 h st) (add 33 (c24 h) (add 4 (c61 h st) (add 9 (c38 h) (add 2 (c77 h) (add 19 (c30 h) (add 20 (c151 h) (add 0 (c57 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c254 : Cut (flags t) 1536 0 := propagate (add 1 (c194 h st) (add 2 (c120 h) (add 17 (c37 h) (add 0 (c66 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c255 : Cut (flags t) 262144 8192 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 12 (c54 h st) (add 10 (c252 h st hn) (add 9 (c254 h st) (add 11 (c223 h st hn) (add 34 (c25 h) (add 4 (c61 h st) (add 2 (c77 h) (add 26 (c253 h st hn) (add 20 (c151 h) (add 27 (c34 h) (add 19 (c57 h st) (add 17 (c147 h) (add 0 (c148 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c256 : Cut (flags t) 2048 8704 := propagate (add 1 (c194 h st) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 12 (c54 h st) (add 4 (c61 h st) (add 18 (c255 h st hn) (add 10 (c221 h st hn) (add 2 (c67 h st) (add 20 (c151 h) (add 19 (c57 h st) (add 17 (c10 h) (add 27 (c172 h) (add 26 (c155 h) (add 34 (c181 h) (add 25 (c16 h) (add 33 (c59 h st) (add 0 (c22 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c257 : Cut (flags t) 2048 8192 := propagate (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 1 (c194 h st) (add 12 (c54 h st) (add 4 (c61 h st) (add 9 (c256 h st hn) (add 2 (c120 h) (add 0 (c123 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c258 : Cut (flags t) 0 8192 := propagate (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 1 (c194 h st) (add 12 (c54 h st) (add 11 (c257 h st hn) (add 9 (c223 h st hn) (add 10 (c4 h) (add 0 (c254 h st) (nil (flags t)))))))))) (by decide +kernel)
include h in
private theorem c259 : Cut (flags t) 0 33818640 := propagate (add 33 (c18 h) (add 34 (c19 h) (add 0 (c182 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c260 : Cut (flags t) 17214079488 8792579092 := propagate (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 13 (c258 h st hn) (add 41 (c199 h st hn) (add 1 (c194 h st) (add 3 (c173 hn) (add 0 (c174 hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c261 : Cut (flags t) 17213948416 8792579092 := propagate (add 17 (c260 h st hn) (add 0 (c210 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c262 : Cut (flags t) 512 2064 := propagate (add 13 (c258 h st hn) (add 41 (c199 h st hn) (add 10 (c254 h st) (add 18 (c227 h st hn) (add 12 (c6 h) (add 2 (c120 h) (add 20 (c40 h) (add 25 (c259 h) (add 26 (c107 h) (add 33 (c157 h) (add 19 (c30 h) (add 34 (c20 h) (add 27 (c48 h) (add 0 (c261 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c263 : Cut (flags t) 512 134219776 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 13 (c258 h st hn) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 4 (c262 h st hn) (add 33 (c189 h st) (add 12 (c6 h) (add 10 (c254 h st) (add 18 (c227 h st hn) (add 34 (c45 h) (add 25 (c23 h) (add 26 (c107 h) (add 19 (c30 h) (add 3 (c73 h) (add 2 (c120 h) (add 20 (c40 h) (add 17 (c15 h) (add 0 (c85 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c264 : Cut (flags t) 512 2048 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 13 (c258 h st hn) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 20 (c40 h) (add 2 (c120 h) (add 12 (c6 h) (add 18 (c227 h st hn) (add 10 (c254 h st) (add 4 (c262 h st hn) (add 33 (c189 h st) (add 34 (c45 h) (add 3 (c73 h) (add 25 (c23 h) (add 26 (c107 h) (add 19 (c30 h) (add 27 (c263 h st hn) (add 17 (c139 h) (add 0 (c140 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c265 : Cut (flags t) 34210832 25971399180 := propagate (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 13 (c258 h st hn) (add 41 (c199 h st hn) (add 1 (c194 h st) (add 20 (c97 hn) (add 0 (c86 hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c266 : Cut (flags t) 16 6144 := propagate (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 1 (c194 h st) (add 13 (c258 h st hn) (add 34 (c45 h) (add 33 (c189 h st) (add 18 (c251 h st hn) (add 25 (c23 h) (add 2 (c79 h) (add 3 (c73 h) (add 9 (c264 h st hn) (add 10 (c0 h) (add 17 (c66 h st) (add 27 (c132 h) (add 26 (c124 h) (add 19 (c155 h) (add 0 (c265 h st hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c267 : Cut (flags t) 5120 262148 := propagate (add 6 (c215 h st hn) (add 13 (c258 h st hn) (add 5 (c214 h st hn) (add 1 (c194 h st) (add 19 (c69 h st) (add 20 (c71 h st) (add 0 (c49 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c268 : Cut (flags t) 528384 0 := propagate (add 6 (c215 h st hn) (add 13 (c258 h st hn) (add 5 (c214 h st hn) (add 20 (c49 h) (add 0 (c56 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c269 : Cut (flags t) 16 2048 := propagate (add 1 (c194 h st) (add 41 (c199 h st hn) (add 13 (c258 h st hn) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 9 (c264 h st hn) (add 33 (c189 h st) (add 34 (c45 h) (add 3 (c73 h) (add 2 (c79 h) (add 18 (c251 h st hn) (add 25 (c23 h) (add 12 (c266 h st hn) (add 10 (c267 h st hn) (add 19 (c268 h st hn) (add 17 (c70 h st) (add 20 (c9 h) (add 27 (c145 h) (add 26 (c80 h) (add 0 (c126 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c270 : Cut (flags t) 0 25769805840 := propagate (add 13 (c258 h st hn) (add 18 (c20 h) (add 0 (c251 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c271 : Cut (flags t) 4096 2048 := propagate (add 13 (c258 h st hn) (add 4 (c269 h st hn) (add 33 (c166 h) (add 34 (c168 h) (add 0 (c270 h st hn) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c272 : Cut (flags t) 0 17180395520 := propagate (add 1 (c194 h st) (add 13 (c258 h st hn) (add 6 (c215 h st hn) (add 4 (c269 h st hn) (add 33 (c270 h st hn) (add 18 (c251 h st hn) (add 25 (c259 h) (add 26 (c44 h) (add 9 (c264 h st hn) (add 12 (c271 h st hn) (add 10 (c0 h) (add 17 (c155 h) (add 2 (c66 h st) (add 20 (c10 h) (add 0 (c122 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c273 : Cut (flags t) 0 17179871232 := propagate (add 1 (c194 h st) (add 5 (c214 h st hn) (add 13 (c258 h st hn) (add 6 (c215 h st hn) (add 9 (c264 h st hn) (add 12 (c271 h st hn) (add 10 (c0 h) (add 4 (c269 h st hn) (add 33 (c270 h st hn) (add 18 (c251 h st hn) (add 25 (c259 h) (add 26 (c44 h) (add 27 (c167 h) (add 19 (c272 h st hn) (add 2 (c160 h) (add 17 (c66 h st) (add 20 (c161 h) (add 0 (c72 h st) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c274 : Cut (flags t) 33554432 2048 := propagate (add 1 (c194 h st) (add 13 (c258 h st hn) (add 41 (c199 h st hn) (add 34 (c273 h st hn) (add 33 (c182 h) (add 9 (c264 h st hn) (add 12 (c271 h st hn) (add 10 (c0 h) (add 26 (c180 h) (add 0 (c175 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c275 : Cut (flags t) 17247372288 8759286296 := propagate (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 13 (c258 h st hn) (add 41 (c199 h st hn) (add 1 (c194 h st) (add 2 (c178 hn) (add 0 (c179 hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c276 : Cut (flags t) 0 2048 := propagate (add 1 (c194 h st) (add 13 (c258 h st hn) (add 41 (c199 h st hn) (add 9 (c264 h st hn) (add 4 (c269 h st hn) (add 12 (c271 h st hn) (add 10 (c0 h) (add 34 (c273 h st hn) (add 33 (c182 h) (add 20 (c35 h) (add 25 (c274 h st hn) (add 18 (c259 h) (add 3 (c163 h) (add 19 (c169 h) (add 26 (c30 h) (add 27 (c181 h) (add 17 (c177 h) (add 0 (c275 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c277 : Cut (flags t) 17179869184 0 := propagate (add 11 (c276 h st hn) (add 13 (c258 h st hn) (add 0 (c46 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c278 : Cut (flags t) 8589934592 0 := propagate (add 11 (c276 h st hn) (add 13 (c258 h st hn) (add 0 (c152 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c279 : Cut (flags t) 4096 0 := propagate (add 11 (c276 h st hn) (add 13 (c258 h st hn) (add 0 (c7 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c280 : Cut (flags t) 16 0 := propagate (add 11 (c276 h st hn) (add 5 (c214 h st hn) (add 12 (c279 h st hn) (add 0 (c61 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c281 : Cut (flags t) 512 0 := propagate (add 11 (c276 h st hn) (add 13 (c258 h st hn) (add 0 (c5 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c282 : Cut (flags t) 262144 0 := propagate (add 34 (c277 h st hn) (add 13 (c258 h st hn) (add 0 (c251 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c283 : Cut (flags t) 0 33554432 := propagate (add 34 (c277 h st hn) (add 33 (c278 h st hn) (add 4 (c280 h st hn) (add 18 (c282 h st hn) (add 0 (c22 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c284 : Cut (flags t) 1024 0 := propagate (add 25 (c283 h st hn) (add 13 (c258 h st hn) (add 11 (c276 h st hn) (add 0 (c113 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c285 : Cut (flags t) 67108864 1572864 := propagate (add 1 (c194 h st) (add 4 (c280 h st hn) (add 9 (c281 h st hn) (add 10 (c284 h st hn) (add 12 (c279 h st hn) (add 18 (c282 h st hn) (add 33 (c278 h st hn) (add 34 (c277 h st hn) (add 41 (c199 h st hn) (add 25 (c283 h st hn) (add 11 (c276 h st hn) (add 13 (c258 h st hn) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 27 (c17 h) (add 3 (c112 h) (add 2 (c9 h) (add 17 (c10 h) (add 0 (c108 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c286 : Cut (flags t) 67108864 524288 := propagate (add 10 (c284 h st hn) (add 4 (c280 h st hn) (add 9 (c281 h st hn) (add 11 (c276 h st hn) (add 1 (c194 h st) (add 12 (c279 h st hn) (add 18 (c282 h st hn) (add 33 (c278 h st hn) (add 34 (c277 h st hn) (add 41 (c199 h st hn) (add 25 (c283 h st hn) (add 5 (c214 h st hn) (add 13 (c258 h st hn) (add 6 (c215 h st hn) (add 27 (c17 h) (add 3 (c112 h) (add 20 (c285 h st hn) (add 2 (c122 h) (add 17 (c129 h) (add 0 (c125 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c287 : Cut (flags t) 67108864 0 := propagate (add 4 (c280 h st hn) (add 5 (c214 h st hn) (add 33 (c278 h st hn) (add 25 (c283 h st hn) (add 11 (c276 h st hn) (add 18 (c282 h st hn) (add 1 (c194 h st) (add 19 (c286 h st hn) (add 2 (c84 h) (add 17 (c118 h) (add 0 (c68 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c288 : Cut (flags t) 134217728 0 := propagate (add 26 (c287 h st hn) (add 41 (c199 h st hn) (add 33 (c278 h st hn) (add 12 (c279 h st hn) (add 25 (c283 h st hn) (add 13 (c258 h st hn) (add 11 (c276 h st hn) (add 0 (c141 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c289 : Cut (flags t) 0 524288 := propagate (add 26 (c287 h st hn) (add 41 (c199 h st hn) (add 12 (c279 h st hn) (add 33 (c278 h st hn) (add 0 (c30 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c290 : Cut (flags t) 4 0 := propagate (add 19 (c289 h st hn) (add 33 (c278 h st hn) (add 5 (c214 h st hn) (add 18 (c282 h st hn) (add 4 (c280 h st hn) (add 0 (c84 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c291 : Cut (flags t) 0 131072 := propagate (add 2 (c290 h st hn) (add 1 (c194 h st) (add 18 (c282 h st hn) (add 11 (c276 h st hn) (add 0 (c68 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c292 : Cut (flags t) 1048576 0 := propagate (add 2 (c290 h st hn) (add 4 (c280 h st hn) (add 9 (c281 h st hn) (add 10 (c284 h st hn) (add 1 (c194 h st) (add 12 (c279 h st hn) (add 18 (c282 h st hn) (add 26 (c287 h st hn) (add 27 (c288 h st hn) (add 33 (c278 h st hn) (add 34 (c277 h st hn) (add 41 (c199 h st hn) (add 25 (c283 h st hn) (add 17 (c291 h st hn) (add 19 (c289 h st hn) (add 11 (c276 h st hn) (add 13 (c258 h st hn) (add 5 (c214 h st hn) (add 6 (c215 h st hn) (add 3 (c98 hn) (add 0 (c99 hn) (nil (flags t))))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c293 : Cut (flags t) 0 8 := propagate (add 20 (c292 h st hn) (add 6 (c215 h st hn) (add 13 (c258 h st hn) (add 19 (c289 h st hn) (add 5 (c214 h st hn) (add 25 (c283 h st hn) (add 41 (c199 h st hn) (add 34 (c277 h st hn) (add 33 (c278 h st hn) (add 27 (c288 h st hn) (add 26 (c287 h st hn) (add 11 (c276 h st hn) (add 18 (c282 h st hn) (add 12 (c279 h st hn) (add 1 (c194 h st) (add 10 (c284 h st hn) (add 9 (c281 h st hn) (add 4 (c280 h st hn) (add 17 (c291 h st hn) (add 2 (c290 h st hn) (add 0 (c87 hn) (nil (flags t))))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c294 : Cut (flags t) 0 0 := propagate (add 3 (c293 h st hn) (add 20 (c292 h st hn) (add 6 (c215 h st hn) (add 5 (c214 h st hn) (add 13 (c258 h st hn) (add 11 (c276 h st hn) (add 19 (c289 h st hn) (add 25 (c283 h st hn) (add 41 (c199 h st hn) (add 34 (c277 h st hn) (add 33 (c278 h st hn) (add 27 (c288 h st hn) (add 26 (c287 h st hn) (add 17 (c291 h st hn) (add 18 (c282 h st hn) (add 12 (c279 h st hn) (add 1 (c194 h st) (add 10 (c284 h st hn) (add 9 (c281 h st hn) (add 4 (c280 h st hn) (add 2 (c290 h st hn) (add 0 (c88 hn) (nil (flags t)))))))))))))))))))))))) (by decide +kernel)
include h st in
theorem cover : Canon 22 t := by
  by_contra hn
  exact c294 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K22
