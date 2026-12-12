module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K5
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 5 t) (st : Stable 5 t) (hn : ¬ Canon 5 t)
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
private theorem c5 : Cut (flags t) 12800 0 := h.colCut 1 1 (by decide +kernel)
include h in
private theorem c6 : Cut (flags t) 0 918020 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c7 : Cut (flags t) 0 1442308 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c8 : Cut (flags t) 0 1704452 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c9 : Cut (flags t) 0 1835524 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c10 : Cut (flags t) 0 1966592 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c11 : Cut (flags t) 393728 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c12 : Cut (flags t) 0 100795400 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c13 : Cut (flags t) 0 167904264 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 0 201458696 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 0 234882056 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 0 235013120 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 33686528 0 := h.colCut 3 0 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 234881024 0 := h.colCut 3 2 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 0 8623753232 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 0 25803620368 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 0 25803622400 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 33818624 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 25803358208 0 := h.colCut 4 2 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 0 8657571872 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 0 2199090892832 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 0 2207613718560 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 0 2207680303136 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 0 2207680823328 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 0 2207680827392 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c30 : Cut (flags t) 2199023783936 0 := h.colCut 5 1 (by decide +kernel)
include h in
private theorem c31 : Cut (flags t) 2207680299008 0 := h.colCut 5 2 (by decide +kernel)
include h in
private theorem c32 : Cut (flags t) 0 2199158530112 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 0 2216338391104 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c34 : Cut (flags t) 0 2216338399232 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c35 : Cut (flags t) 2199024312320 0 := h.colCut 6 1 (by decide +kernel)
include h in
private theorem c36 : Cut (flags t) 2216337342464 0 := h.colCut 6 2 (by decide +kernel)
include h in
private theorem c37 : Cut (flags t) 132608 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c38 : Cut (flags t) 1057280 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c39 : Cut (flags t) 67764260 0 := h.pairCut 2 5 (by decide +kernel)
include h in
private theorem c40 : Cut (flags t) 2199158137412 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c41 : Cut (flags t) 135397444 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c42 : Cut (flags t) 17181179972 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c43 : Cut (flags t) 8657436696 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c44 : Cut (flags t) 17314480152 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c45 : Cut (flags t) 8657439744 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c46 : Cut (flags t) 33554456 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c47 : Cut (flags t) 33557504 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c48 : Cut (flags t) 33947648 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c49 : Cut (flags t) 8690597888 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c50 : Cut (flags t) 17347641344 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c51 : Cut (flags t) 67764264 0 := h.pairCut 3 5 (by decide +kernel)
include h in
private theorem c52 : Cut (flags t) 134227016 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c53 : Cut (flags t) 135397448 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c54 : Cut (flags t) 8589940784 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c55 : Cut (flags t) 8590721072 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c56 : Cut (flags t) 17179879504 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c57 : Cut (flags t) 17181179984 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c58 : Cut (flags t) 17347641424 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c59 : Cut (flags t) 1585248 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c60 : Cut (flags t) 201338976 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c61 : Cut (flags t) 202899552 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c62 : Cut (flags t) 25971142656 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c63 : Cut (flags t) 2199023255648 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c64 : Cut (flags t) 2199023267840 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c65 : Cut (flags t) 2199024828416 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c66 : Cut (flags t) 2199224582144 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c67 : Cut (flags t) 2224793059328 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c68 : Cut (flags t) 32 64 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c69 : Cut (flags t) 4192 8192 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c70 : Cut (flags t) 536672 1048576 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c71 : Cut (flags t) 524384 1060864 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c72 : Cut (flags t) 67121248 135790592 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c73 : Cut (flags t) 68681824 134230016 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c74 : Cut (flags t) 67108960 135802880 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c75 : Cut (flags t) 8589946976 17382768640 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c76 : Cut (flags t) 8 16 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c77 : Cut (flags t) 1048 2048 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c78 : Cut (flags t) 131096 265216 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c79 : Cut (flags t) 131072 265240 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c80 : Cut (flags t) 2 4 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c81 : Cut (flags t) 1024 131078 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c82 : Cut (flags t) 2048 393222 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c83 : Cut (flags t) 6144 655366 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c84 : Cut (flags t) 4096 917510 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c85 : Cut (flags t) 67905632 135402502 := symCut h.toModel st (![0,2,1,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c86 : Cut (flags t) 6168 786438 := symCut h.toModel st (![0,2,1,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c87 : Cut (flags t) 6144 786462 := symCut h.toModel st (![0,2,1,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c88 : Cut (flags t) 10240 1835038 := symCut h.toModel st (![0,2,1,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c89 : Cut (flags t) 68298752 8590726174 := symCut h.toModel st (![0,2,1,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c90 : Cut (flags t) 2 8 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c91 : Cut (flags t) 4 24 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c92 : Cut (flags t) 532 33554442 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c93 : Cut (flags t) 2068 33685514 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c94 : Cut (flags t) 2580 131082 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c95 : Cut (flags t) 2048 33685534 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c96 : Cut (flags t) 6164 100663306 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c97 : Cut (flags t) 4116 100794378 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c98 : Cut (flags t) 6144 100663326 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c99 : Cut (flags t) 4628 67239946 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c100 : Cut (flags t) 10260 234881034 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c101 : Cut (flags t) 10240 234881054 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c102 : Cut (flags t) 14356 167772170 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c103 : Cut (flags t) 14336 167772190 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c104 : Cut (flags t) 657428 8824815626 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c105 : Cut (flags t) 661524 8757706762 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c106 : Cut (flags t) 665620 8690597898 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c107 : Cut (flags t) 532500 8690731018 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c108 : Cut (flags t) 665600 8690597918 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c109 : Cut (flags t) 533012 8657176586 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c110 : Cut (flags t) 536596 8623622154 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c111 : Cut (flags t) 1185812 25937575946 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c112 : Cut (flags t) 1053204 25904154634 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c113 : Cut (flags t) 8 32 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c114 : Cut (flags t) 16 96 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c115 : Cut (flags t) 1144 4096 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c116 : Cut (flags t) 1104 4136 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c117 : Cut (flags t) 2168 12288 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c118 : Cut (flags t) 3152 8232 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c119 : Cut (flags t) 2128 12328 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c120 : Cut (flags t) 141432 529408 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c121 : Cut (flags t) 136272 534568 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c122 : Cut (flags t) 141392 529448 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c123 : Cut (flags t) 141312 529528 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c124 : Cut (flags t) 403576 1053696 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c125 : Cut (flags t) 403536 1053736 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c126 : Cut (flags t) 267344 1583144 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c127 : Cut (flags t) 34220112 2199024571432 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c128 : Cut (flags t) 34870352 2199023921192 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c129 : Cut (flags t) 134883448 2207614505984 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c130 : Cut (flags t) 580 2199023255586 := symCut h.toModel st (![0,5,6,3,4,1,2]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c131 : Cut (flags t) 1092 2199090364450 := symCut h.toModel st (![0,5,6,3,4,1,2]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c132 : Cut (flags t) 2116 2207680299042 := symCut h.toModel st (![0,5,6,3,4,1,2]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c133 : Cut (flags t) 9284 2207613714466 := symCut h.toModel st (![0,5,6,3,4,1,2]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c134 : Cut (flags t) 10308 2199090888738 := symCut h.toModel st (![0,5,6,3,4,1,2]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c135 : Cut (flags t) 141380 2199224582178 := symCut h.toModel st (![0,5,6,3,4,1,2]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c136 : Cut (flags t) 139844 8791261218 := symCut h.toModel st (![0,5,6,3,4,1,2]) (![2,1,0]) (by decide +kernel)
include h st in
private theorem c137 : Cut (flags t) 533108 17314220042 := symCut h.toModel st (![0,3,4,1,2,6,5]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c138 : Cut (flags t) 1190004 25937575946 := symCut h.toModel st (![0,3,4,1,2,6,5]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c139 : Cut (flags t) 1104 524334 := symCut h.toModel st (![0,2,1,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c140 : Cut (flags t) 2168 1572870 := symCut h.toModel st (![0,2,1,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c141 : Cut (flags t) 2128 1572910 := symCut h.toModel st (![0,2,1,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c142 : Cut (flags t) 4176 1703982 := symCut h.toModel st (![0,2,1,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c143 : Cut (flags t) 14416 786478 := symCut h.toModel st (![0,2,1,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c144 : Cut (flags t) 34740304 2199024051246 := symCut h.toModel st (![0,2,1,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c145 : Cut (flags t) 134623312 2207614766126 := symCut h.toModel st (![0,2,1,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c146 : Cut (flags t) 4692 201327658 := symCut h.toModel st (![0,3,4,5,6,1,2]) (![2,0,1]) (by decide +kernel)
include h in
private theorem c147 : Cut (flags t) 12288 201327616 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c148 : Cut (flags t) 393216 17315135488 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include hn in
private theorem c149 : Cut (flags t) 665720 2225029256710 := reject hn (by decide +kernel)
include h in
private theorem c150 : Cut (flags t) 512 6 := h.momentCut {1,2} {0,1} (1) (by decide +kernel)
include h in
private theorem c151 : Cut (flags t) 393216 8657567744 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c152 : Cut (flags t) 1572864 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c153 : Cut (flags t) 528384 38 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c154 : Cut (flags t) 132096 14 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c155 : Cut (flags t) 1976440 0 := h.totalCut (by decide +kernel)
include h in
private theorem c156 : Cut (flags t) 33816576 17315135488 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c157 : Cut (flags t) 33555456 8657047552 := h.momentCut {1,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c158 : Cut (flags t) 33685504 17315135488 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c159 : Cut (flags t) 12288 25769805824 := h.momentCut {1,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c160 : Cut (flags t) 8704 134349824 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c161 : Cut (flags t) 67250292 2224962672138 := reject hn (by decide +kernel)
include hn in
private theorem c162 : Cut (flags t) 67251316 2224962671114 := reject hn (by decide +kernel)
include h in
private theorem c163 : Cut (flags t) 124 0 := h.momentCut {0,2,3,4,5,6} ∅ (2) (by decide +kernel)
include h in
private theorem c164 : Cut (flags t) 262164 33688074 := h.momentCut {0,2,4} ∅ (1) (by decide +kernel)
include h in
private theorem c165 : Cut (flags t) 67764224 5632 := h.momentCut {2,3,5} {2} (1) (by decide +kernel)
include h in
private theorem c166 : Cut (flags t) 3072 17314095104 := h.momentCut {1,3,4} {0} (1) (by decide +kernel)
include hn in
private theorem c167 : Cut (flags t) 68294736 2224961627694 := reject hn (by decide +kernel)
include hn in
private theorem c168 : Cut (flags t) 68298864 2224961623566 := reject hn (by decide +kernel)
include hn in
private theorem c169 : Cut (flags t) 68302960 2224961619470 := reject hn (by decide +kernel)
include h in
private theorem c170 : Cut (flags t) 1056768 134349824 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c171 : Cut (flags t) 68556880 2224961365550 := reject hn (by decide +kernel)
include h in
private theorem c172 : Cut (flags t) 264192 8590462976 := h.momentCut {1,2,4} {0} (1) (by decide +kernel)
include hn in
private theorem c173 : Cut (flags t) 68565072 2224961357358 := reject hn (by decide +kernel)
include h in
private theorem c174 : Cut (flags t) 68565104 0 := h.totalCut (by decide +kernel)
include h in
private theorem c175 : Cut (flags t) 100663296 917504 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c176 : Cut (flags t) 101196916 2224928725514 := reject hn (by decide +kernel)
include hn in
private theorem c177 : Cut (flags t) 101197908 2224928724522 := reject hn (by decide +kernel)
include hn in
private theorem c178 : Cut (flags t) 101197940 2224928724490 := reject hn (by decide +kernel)
include hn in
private theorem c179 : Cut (flags t) 101202004 2224928720426 := reject hn (by decide +kernel)
include h in
private theorem c180 : Cut (flags t) 33556480 17314095104 := h.momentCut {1,3,4} {0} (1) (by decide +kernel)
include hn in
private theorem c181 : Cut (flags t) 101853296 2224928069134 := reject hn (by decide +kernel)
include h in
private theorem c182 : Cut (flags t) 101853300 0 := h.totalCut (by decide +kernel)
include h in
private theorem c183 : Cut (flags t) 101857364 0 := h.totalCut (by decide +kernel)
include h in
private theorem c184 : Cut (flags t) 101857392 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c185 : Cut (flags t) 134883440 2224895038990 := reject hn (by decide +kernel)
include h in
private theorem c186 : Cut (flags t) 134217800 1179652 := h.momentCut {0,3,6} {2} (1) (by decide +kernel)
include h in
private theorem c187 : Cut (flags t) 135144564 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c188 : Cut (flags t) 135145584 2224894776846 := reject hn (by decide +kernel)
include h in
private theorem c189 : Cut (flags t) 135405568 0 := h.momentCut {1,2,3,6} ∅ (1) (by decide +kernel)
include h in
private theorem c190 : Cut (flags t) 136063096 0 := h.totalCut (by decide +kernel)
include h in
private theorem c191 : Cut (flags t) 167917684 0 := h.totalCut (by decide +kernel)
include h in
private theorem c192 : Cut (flags t) 167772160 1441792 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c193 : Cut (flags t) 168436340 0 := h.totalCut (by decide +kernel)
include h in
private theorem c194 : Cut (flags t) 33556480 8657047552 := h.momentCut {1,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c195 : Cut (flags t) 168835188 0 := h.totalCut (by decide +kernel)
include h in
private theorem c196 : Cut (flags t) 201458788 0 := h.momentCut {1,2,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c197 : Cut (flags t) 201463892 2224828458538 := reject hn (by decide +kernel)
include h in
private theorem c198 : Cut (flags t) 201457764 25803620352 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c199 : Cut (flags t) 201472084 2224828450346 := reject hn (by decide +kernel)
include h in
private theorem c200 : Cut (flags t) 264192 17180925952 := h.momentCut {1,2,4} {0} (1) (by decide +kernel)
include h in
private theorem c201 : Cut (flags t) 393216 28 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c202 : Cut (flags t) 201734228 0 := h.totalCut (by decide +kernel)
include h in
private theorem c203 : Cut (flags t) 201981952 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c204 : Cut (flags t) 202123344 2224827799086 := reject hn (by decide +kernel)
include hn in
private theorem c205 : Cut (flags t) 202123376 2224827799054 := reject hn (by decide +kernel)
include h in
private theorem c206 : Cut (flags t) 202506240 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c207 : Cut (flags t) 203171920 2224826750510 := reject hn (by decide +kernel)
include h in
private theorem c208 : Cut (flags t) 132096 67637248 := h.momentCut {1,2,3} {0} (1) (by decide +kernel)
include h in
private theorem c209 : Cut (flags t) 8590458932 0 := h.momentCut {0,2,4,5} ∅ (1) (by decide +kernel)
include hn in
private theorem c210 : Cut (flags t) 8590600312 2216439322118 := reject hn (by decide +kernel)
include h in
private theorem c211 : Cut (flags t) 8591127668 0 := h.totalCut (by decide +kernel)
include h in
private theorem c212 : Cut (flags t) 8591648888 0 := h.totalCut (by decide +kernel)
include h in
private theorem c213 : Cut (flags t) 8623489024 917504 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c214 : Cut (flags t) 33554432 24 := h.momentCut {3,4} {0,2} (1) (by decide +kernel)
include h in
private theorem c215 : Cut (flags t) 8589934640 786436 := h.momentCut {0,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c216 : Cut (flags t) 8624679028 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c217 : Cut (flags t) 8625203280 2216404719150 := reject hn (by decide +kernel)
include h in
private theorem c218 : Cut (flags t) 8625203312 0 := h.totalCut (by decide +kernel)
include h in
private theorem c219 : Cut (flags t) 8589934640 6146 := h.momentCut {0,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c220 : Cut (flags t) 8657184884 2216372737546 := reject hn (by decide +kernel)
include h in
private theorem c221 : Cut (flags t) 8657185908 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c222 : Cut (flags t) 8657186900 2216372735530 := reject hn (by decide +kernel)
include h in
private theorem c223 : Cut (flags t) 67122176 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c224 : Cut (flags t) 8657698816 0 := h.momentCut {2,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c225 : Cut (flags t) 8657048576 0 := h.momentCut {1,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c226 : Cut (flags t) 8657049600 0 := h.momentCut {1,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c227 : Cut (flags t) 8657043456 56 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include hn in
private theorem c228 : Cut (flags t) 8658233440 2216371688990 := reject hn (by decide +kernel)
include h in
private theorem c229 : Cut (flags t) 8658233460 0 := h.totalCut (by decide +kernel)
include h in
private theorem c230 : Cut (flags t) 1056768 17180133376 := h.momentCut {1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c231 : Cut (flags t) 8658495600 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c232 : Cut (flags t) 8658497616 2216371424814 := reject hn (by decide +kernel)
include h in
private theorem c233 : Cut (flags t) 8658497648 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c234 : Cut (flags t) 8724293748 2216305628682 := reject hn (by decide +kernel)
include hn in
private theorem c235 : Cut (flags t) 8724295764 2216305626666 := reject hn (by decide +kernel)
include hn in
private theorem c236 : Cut (flags t) 8724295796 2216305626634 := reject hn (by decide +kernel)
include h in
private theorem c237 : Cut (flags t) 8724296820 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c238 : Cut (flags t) 8724555888 2216305366542 := reject hn (by decide +kernel)
include h in
private theorem c239 : Cut (flags t) 8724555892 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c240 : Cut (flags t) 8724557904 2216305364526 := reject hn (by decide +kernel)
include h in
private theorem c241 : Cut (flags t) 393236 3586 := h.momentCut {0,2,3,4} ∅ (1) (by decide +kernel)
include hn in
private theorem c242 : Cut (flags t) 8724557936 2216305364494 := reject hn (by decide +kernel)
include h in
private theorem c243 : Cut (flags t) 8724557944 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c244 : Cut (flags t) 8724817920 2216305104510 := reject hn (by decide +kernel)
include hn in
private theorem c245 : Cut (flags t) 8724817984 2216305104446 := reject hn (by decide +kernel)
include hn in
private theorem c246 : Cut (flags t) 8724818000 2216305104430 := reject hn (by decide +kernel)
include hn in
private theorem c247 : Cut (flags t) 8724818004 2216305104426 := reject hn (by decide +kernel)
include hn in
private theorem c248 : Cut (flags t) 8724818016 2216305104414 := reject hn (by decide +kernel)
include hn in
private theorem c249 : Cut (flags t) 8724818032 2216305104398 := reject hn (by decide +kernel)
include h in
private theorem c250 : Cut (flags t) 8724818040 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c251 : Cut (flags t) 8724820052 2216305102378 := reject hn (by decide +kernel)
include h in
private theorem c252 : Cut (flags t) 135397376 9728 := h.momentCut {2,3,6} {2} (1) (by decide +kernel)
include h in
private theorem c253 : Cut (flags t) 8725473400 0 := h.totalCut (by decide +kernel)
include h in
private theorem c254 : Cut (flags t) 8725475448 0 := h.totalCut (by decide +kernel)
include h in
private theorem c255 : Cut (flags t) 8757840500 0 := h.totalCut (by decide +kernel)
include h in
private theorem c256 : Cut (flags t) 8623495168 0 := h.momentCut {1,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c257 : Cut (flags t) 8757848180 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c258 : Cut (flags t) 8757850196 2216272072234 := reject hn (by decide +kernel)
include h in
private theorem c259 : Cut (flags t) 8757850228 0 := h.totalCut (by decide +kernel)
include h in
private theorem c260 : Cut (flags t) 33816596 3586 := h.momentCut {0,2,3,4} ∅ (1) (by decide +kernel)
include h in
private theorem c261 : Cut (flags t) 168047732 0 := h.totalCut (by decide +kernel)
include h in
private theorem c262 : Cut (flags t) 8758372464 0 := h.totalCut (by decide +kernel)
include h in
private theorem c263 : Cut (flags t) 8758374484 0 := h.totalCut (by decide +kernel)
include h in
private theorem c264 : Cut (flags t) 8759029840 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c265 : Cut (flags t) 8759289940 0 := h.totalCut (by decide +kernel)
include h in
private theorem c266 : Cut (flags t) 8791402612 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c267 : Cut (flags t) 8791404628 2216238517802 := reject hn (by decide +kernel)
include h in
private theorem c268 : Cut (flags t) 8791664752 0 := h.totalCut (by decide +kernel)
include h in
private theorem c269 : Cut (flags t) 8791666768 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c270 : Cut (flags t) 8791797844 2216238124586 := reject hn (by decide +kernel)
include h in
private theorem c271 : Cut (flags t) 8792057936 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c272 : Cut (flags t) 8792582224 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c273 : Cut (flags t) 8792584272 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c274 : Cut (flags t) 17179869296 234881032 := h.momentCut {0,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c275 : Cut (flags t) 17213699188 0 := h.totalCut (by decide +kernel)
include h in
private theorem c276 : Cut (flags t) 17214087796 0 := h.totalCut (by decide +kernel)
include h in
private theorem c277 : Cut (flags t) 17179869264 2207780962344 := h.momentCut {0,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c278 : Cut (flags t) 17247118452 2207782803978 := reject hn (by decide +kernel)
include h in
private theorem c279 : Cut (flags t) 17247380596 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c280 : Cut (flags t) 17247511668 2207782410762 := reject hn (by decide +kernel)
include h in
private theorem c281 : Cut (flags t) 17180917844 0 := h.momentCut {0,2,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c282 : Cut (flags t) 17248170096 2207781752334 := reject hn (by decide +kernel)
include hn in
private theorem c283 : Cut (flags t) 17280669780 2207749252650 := reject hn (by decide +kernel)
include h in
private theorem c284 : Cut (flags t) 17280672372 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c285 : Cut (flags t) 17280675924 2207749246506 := reject hn (by decide +kernel)
include h in
private theorem c286 : Cut (flags t) 17280803956 0 := h.totalCut (by decide +kernel)
include h in
private theorem c287 : Cut (flags t) 67638272 0 := h.momentCut {1,2,3,5} ∅ (1) (by decide +kernel)
include h in
private theorem c288 : Cut (flags t) 17213423616 1441792 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c289 : Cut (flags t) 17281194068 0 := h.totalCut (by decide +kernel)
include h in
private theorem c290 : Cut (flags t) 17281724496 0 := h.weightCut 2 (by decide +kernel)
include hn in
private theorem c291 : Cut (flags t) 17314230388 2207715692042 := reject hn (by decide +kernel)
include h in
private theorem c292 : Cut (flags t) 17314231412 0 := h.totalCut (by decide +kernel)
include h in
private theorem c293 : Cut (flags t) 17314751604 0 := h.totalCut (by decide +kernel)
include h in
private theorem c294 : Cut (flags t) 528384 8590198784 := h.momentCut {1,2,5} {1} (1) (by decide +kernel)
include hn in
private theorem c295 : Cut (flags t) 17381333076 2207648589354 := reject hn (by decide +kernel)
include hn in
private theorem c296 : Cut (flags t) 17381339220 2207648583210 := reject hn (by decide +kernel)
include h in
private theorem c297 : Cut (flags t) 17381595220 0 := h.totalCut (by decide +kernel)
include h in
private theorem c298 : Cut (flags t) 17381729396 0 := h.totalCut (by decide +kernel)
include h in
private theorem c299 : Cut (flags t) 17315397632 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c300 : Cut (flags t) 25769803776 1835008 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c301 : Cut (flags t) 25837318224 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c302 : Cut (flags t) 25838102624 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c303 : Cut (flags t) 25838104656 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c304 : Cut (flags t) 25904427088 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c305 : Cut (flags t) 25769814016 0 := h.momentCut {1,4,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c306 : Cut (flags t) 25904689236 0 := h.totalCut (by decide +kernel)
include h in
private theorem c307 : Cut (flags t) 2199024304128 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c308 : Cut (flags t) 1310804 0 := h.momentCut {0,2,4,6} ∅ (1) (by decide +kernel)
include hn in
private theorem c309 : Cut (flags t) 2199090501716 25939420714 := reject hn (by decide +kernel)
include hn in
private theorem c310 : Cut (flags t) 2199091812432 25938109998 := reject hn (by decide +kernel)
include h in
private theorem c311 : Cut (flags t) 2199023779840 25770065920 := h.momentCut {2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c312 : Cut (flags t) 167772160 11264 := h.momentCut {3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c313 : Cut (flags t) 33685504 8657567744 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c314 : Cut (flags t) 2199023255552 96 := h.momentCut {5,6} {1,2} (1) (by decide +kernel)
include hn in
private theorem c315 : Cut (flags t) 2207748073536 17281848894 := reject hn (by decide +kernel)
include h in
private theorem c316 : Cut (flags t) 2207748073552 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c317 : Cut (flags t) 2207781102164 0 := h.totalCut (by decide +kernel)
include h in
private theorem c318 : Cut (flags t) 2207781233236 0 := h.totalCut (by decide +kernel)
include h in
private theorem c319 : Cut (flags t) 2216203124736 1835008 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c320 : Cut (flags t) 2216270633044 0 := h.totalCut (by decide +kernel)
include h in
private theorem c321 : Cut (flags t) 2216271419472 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c322 : Cut (flags t) 2216304054868 0 := h.totalCut (by decide +kernel)
include h in
private theorem c323 : Cut (flags t) 17281196628 0 := h.totalCut (by decide +kernel)
include h st in
private theorem c324 : Cut (flags t) 512 4 := propagate (add 1 (c80 h st) (add 0 (c150 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c325 : Cut (flags t) 2199023255552 64 := propagate (add 5 (c68 h st) (add 0 (c314 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c326 : Cut (flags t) 2216204435456 0 := propagate (add 27 (c36 h) (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 2 (c42 h) (add 4 (c57 h) (add 25 (c214 h) (add 17 (c201 h) (add 10 (c13 h) (add 0 (c81 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c327 : Cut (flags t) 2216204173312 4 := propagate (add 18 (c326 h st) (add 19 (c65 h) (add 13 (c35 h) (add 33 (c67 h) (add 27 (c36 h) (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 9 (c150 h) (add 17 (c6 h) (add 10 (c154 h) (add 11 (c1 h) (add 12 (c2 h) (add 4 (c87 h st) (add 26 (c321 h) (add 25 (c15 h) (add 0 (c313 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c328 : Cut (flags t) 2216204173312 0 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 2 (c327 h st) (add 4 (c281 h) (add 0 (c91 h st) (nil (flags t)))))))) (by decide +kernel)
include h st in
private theorem c329 : Cut (flags t) 2216203124752 4608 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 10 (c116 h st) (add 1 (c90 h st) (add 13 (c2 h) (add 11 (c0 h) (add 0 (c56 h) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c330 : Cut (flags t) 2199023255568 12288 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 10 (c116 h st) (add 1 (c90 h st) (add 11 (c119 h st) (add 0 (c4 h) (nil (flags t))))))))) (by decide +kernel)
include h st in
private theorem c331 : Cut (flags t) 2216203649028 0 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 4 (c91 h st) (add 33 (c67 h) (add 27 (c36 h) (add 1 (c90 h st) (add 12 (c30 h) (add 10 (c116 h st) (add 9 (c329 h st) (add 13 (c330 h st) (add 17 (c160 h) (add 25 (c92 h st) (add 26 (c136 h st) (add 0 (c323 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c332 : Cut (flags t) 2216203132932 0 := propagate (add 20 (c328 h st) (add 19 (c331 h st) (add 18 (c319 h) (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 4 (c91 h st) (add 27 (c36 h) (add 12 (c64 h) (add 10 (c116 h st) (add 9 (c329 h st) (add 17 (c160 h) (add 0 (c11 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c333 : Cut (flags t) 2216203255812 0 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 4 (c91 h st) (add 13 (c332 h st) (add 12 (c330 h st) (add 20 (c328 h st) (add 19 (c331 h st) (add 18 (c319 h) (add 33 (c67 h) (add 1 (c90 h st) (add 9 (c11 h) (add 26 (c151 h) (add 11 (c320 h) (add 10 (c1 h) (add 0 (c121 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c334 : Cut (flags t) 267344 1581096 := propagate (add 11 (c126 h st) (add 0 (c118 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c335 : Cut (flags t) 2216203124740 0 := propagate (add 20 (c328 h st) (add 27 (c36 h) (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 4 (c91 h st) (add 19 (c331 h st) (add 18 (c319 h) (add 13 (c332 h st) (add 12 (c330 h st) (add 17 (c333 h st) (add 10 (c334 h st) (add 25 (c13 h) (add 26 (c14 h) (add 11 (c22 h) (add 9 (c322 h) (add 0 (c1 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c336 : Cut (flags t) 2216203124752 0 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 2 (c335 h st) (add 9 (c150 h) (add 20 (c328 h st) (add 12 (c329 h st) (add 19 (c30 h) (add 13 (c64 h) (add 11 (c141 h st) (add 10 (c139 h st) (add 0 (c1 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c337 : Cut (flags t) 2216203124736 9216 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 4 (c336 h st) (add 25 (c214 h) (add 1 (c90 h st) (add 2 (c335 h st) (add 9 (c150 h) (add 27 (c36 h) (add 12 (c2 h) (add 17 (c13 h) (add 11 (c1 h) (add 19 (c30 h) (add 18 (c201 h) (add 0 (c87 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c338 : Cut (flags t) 1024 12 := propagate (add 1 (c90 h st) (add 17 (c81 h st) (add 0 (c154 h) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c339 : Cut (flags t) 2216203124736 0 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 27 (c36 h) (add 20 (c328 h st) (add 2 (c335 h st) (add 9 (c150 h) (add 4 (c336 h st) (add 25 (c214 h) (add 10 (c338 h st) (add 17 (c13 h) (add 26 (c15 h) (add 13 (c337 h st) (add 18 (c201 h) (add 12 (c64 h) (add 19 (c319 h) (add 0 (c165 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c340 : Cut (flags t) 2207613855808 17281848894 := propagate (add 27 (c315 hn) (add 0 (c101 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c341 : Cut (flags t) 2199023394816 20 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 9 (c150 h) (add 10 (c338 h st) (add 12 (c64 h) (add 11 (c0 h) (add 20 (c35 h) (add 34 (c339 h st) (add 25 (c214 h) (add 18 (c201 h) (add 19 (c9 h) (add 33 (c20 h) (add 26 (c165 h) (add 0 (c340 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c342 : Cut (flags t) 2199023394816 4 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 9 (c150 h) (add 10 (c338 h st) (add 12 (c64 h) (add 11 (c0 h) (add 20 (c35 h) (add 34 (c339 h st) (add 4 (c341 h st hn) (add 18 (c125 h st) (add 19 (c141 h st) (add 33 (c311 h) (add 27 (c316 h) (add 26 (c165 h) (add 25 (c158 h) (add 0 (c15 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c343 : Cut (flags t) 2199023263744 4 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 10 (c338 h st) (add 1 (c90 h st) (add 9 (c150 h) (add 12 (c64 h) (add 11 (c0 h) (add 17 (c342 h st hn) (add 18 (c82 h st) (add 25 (c22 h) (add 27 (c13 h) (add 26 (c12 h) (add 0 (c66 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c344 : Cut (flags t) 2199023517696 4 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 10 (c338 h st) (add 9 (c150 h) (add 13 (c343 h st hn) (add 12 (c2 h) (add 11 (c1 h) (add 19 (c30 h) (add 17 (c83 h st) (add 34 (c339 h st) (add 20 (c200 h) (add 4 (c201 h) (add 25 (c22 h) (add 27 (c252 h) (add 26 (c15 h) (add 33 (c31 h) (add 0 (c310 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c345 : Cut (flags t) 2199023255552 4 := propagate (add 34 (c339 h st) (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 9 (c150 h) (add 10 (c338 h st) (add 13 (c343 h st hn) (add 12 (c2 h) (add 11 (c1 h) (add 19 (c30 h) (add 17 (c83 h st) (add 18 (c344 h st hn) (add 20 (c9 h) (add 27 (c252 h) (add 33 (c307 h) (add 25 (c180 h) (add 26 (c31 h) (add 0 (c15 h) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c346 : Cut (flags t) 2199090501716 25938372138 := propagate (add 20 (c309 hn) (add 0 (c111 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c347 : Cut (flags t) 2199023386624 33826304 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 11 (c1 h) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 12 (c330 h st) (add 19 (c30 h) (add 34 (c339 h st) (add 26 (c96 h st) (add 33 (c31 h) (add 27 (c66 h) (add 0 (c346 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c348 : Cut (flags t) 2199056943104 8192 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 12 (c330 h st) (add 19 (c30 h) (add 34 (c339 h st) (add 33 (c256 h) (add 27 (c180 h) (add 26 (c313 h) (add 0 (c66 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c349 : Cut (flags t) 2199023386624 9728 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 34 (c339 h st) (add 1 (c90 h st) (add 11 (c1 h) (add 25 (c348 h st hn) (add 18 (c347 h st hn) (add 20 (c200 h) (add 0 (c308 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c350 : Cut (flags t) 2199023386624 9216 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 12 (c330 h st) (add 34 (c339 h st) (add 1 (c90 h st) (add 9 (c349 h st hn) (add 25 (c92 h st) (add 18 (c11 h) (add 11 (c348 h st hn) (add 27 (c312 h) (add 20 (c158 h) (add 26 (c146 h st) (add 33 (c307 h) (add 0 (c31 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c351 : Cut (flags t) 2199023256064 9216 := propagate (add 17 (c350 h st hn) (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 12 (c330 h st) (add 19 (c30 h) (add 34 (c339 h st) (add 1 (c90 h st) (add 25 (c92 h st) (add 11 (c94 h st) (add 26 (c99 h st) (add 27 (c312 h) (add 33 (c31 h) (add 18 (c175 h) (add 20 (c112 h st) (add 0 (c156 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c352 : Cut (flags t) 2199023255552 9216 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 12 (c330 h st) (add 19 (c30 h) (add 34 (c339 h st) (add 1 (c90 h st) (add 17 (c350 h st hn) (add 9 (c351 h st hn) (add 11 (c1 h) (add 25 (c93 h st) (add 18 (c22 h) (add 33 (c256 h) (add 20 (c10 h) (add 0 (c307 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c353 : Cut (flags t) 2199023255552 270848 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 12 (c330 h st) (add 19 (c30 h) (add 10 (c352 h st hn) (add 11 (c118 h st) (add 17 (c121 h st) (add 34 (c339 h st) (add 1 (c90 h st) (add 20 (c10 h) (add 33 (c307 h) (add 26 (c31 h) (add 25 (c213 h) (add 0 (c97 h st) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c354 : Cut (flags t) 2199023517696 8192 := propagate (add 10 (c352 h st hn) (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 12 (c330 h st) (add 19 (c30 h) (add 20 (c308 h) (add 0 (c334 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c355 : Cut (flags t) 2199023255552 8192 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 1 (c90 h st) (add 12 (c330 h st) (add 19 (c30 h) (add 10 (c352 h st hn) (add 11 (c118 h st) (add 17 (c121 h st) (add 18 (c354 h st hn) (add 9 (c353 h st hn) (add 25 (c92 h st) (add 26 (c99 h st) (add 0 (c175 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c356 : Cut (flags t) 2199023256064 393216 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 25 (c92 h st) (add 13 (c355 h st hn) (add 12 (c64 h) (add 10 (c116 h st) (add 20 (c35 h) (add 27 (c160 h) (add 0 (c192 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c357 : Cut (flags t) 2199023387136 0 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 25 (c92 h st) (add 13 (c355 h st hn) (add 12 (c64 h) (add 20 (c35 h) (add 34 (c339 h st) (add 27 (c158 h) (add 26 (c66 h) (add 33 (c317 h) (add 19 (c24 h) (add 0 (c40 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c358 : Cut (flags t) 2199023256064 0 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 13 (c355 h st hn) (add 12 (c64 h) (add 10 (c116 h st) (add 1 (c90 h st) (add 25 (c92 h st) (add 17 (c357 h st hn) (add 27 (c160 h) (add 11 (c94 h st) (add 18 (c356 h st hn) (add 26 (c66 h) (add 33 (c318 h) (add 19 (c109 h st) (add 0 (c24 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c359 : Cut (flags t) 2199023517696 0 := propagate (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 13 (c355 h st hn) (add 12 (c64 h) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 10 (c116 h st) (add 9 (c358 h st hn) (add 11 (c0 h) (add 20 (c35 h) (add 25 (c22 h) (add 17 (c125 h st) (add 0 (c93 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c360 : Cut (flags t) 2199023255552 131072 := propagate (add 18 (c359 h st hn) (add 6 (c325 h st) (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 13 (c355 h st hn) (add 12 (c64 h) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 10 (c116 h st) (add 9 (c358 h st hn) (add 11 (c0 h) (add 20 (c35 h) (add 34 (c339 h st) (add 25 (c93 h st) (add 19 (c10 h) (add 27 (c192 h) (add 33 (c311 h) (add 26 (c14 h) (add 0 (c31 h) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c361 : Cut (flags t) 2199023255616 0 := propagate (add 5 (c63 h) (add 3 (c113 h st) (add 1 (c90 h st) (add 34 (c339 h st) (add 2 (c345 h st hn) (add 4 (c91 h st) (add 13 (c355 h st hn) (add 20 (c35 h) (add 12 (c64 h) (add 10 (c116 h st) (add 9 (c358 h st hn) (add 11 (c0 h) (add 18 (c359 h st hn) (add 17 (c360 h st hn) (add 19 (c122 h st) (add 33 (c311 h) (add 26 (c165 h) (add 27 (c316 h) (add 25 (c158 h) (add 0 (c100 h st) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c362 : Cut (flags t) 2199023255552 0 := propagate (add 6 (c325 h st) (add 0 (c361 h st hn) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c363 : Cut (flags t) 657428 167773192 := propagate (add 26 (c15 h) (add 1 (c90 h st) (add 9 (c92 h st) (add 12 (c165 h) (add 33 (c224 h) (add 0 (c105 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c364 : Cut (flags t) 6164 8758755336 := propagate (add 41 (c362 h st hn) (add 1 (c90 h st) (add 13 (c102 h st) (add 6 (c32 h) (add 34 (c34 h) (add 5 (c69 h st) (add 0 (c277 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c365 : Cut (flags t) 133140 8759018504 := propagate (add 41 (c362 h st hn) (add 19 (c363 h st) (add 26 (c15 h) (add 1 (c90 h st) (add 9 (c92 h st) (add 12 (c364 h st hn) (add 5 (c26 h) (add 13 (c2 h) (add 6 (c68 h st) (add 34 (c56 h) (add 0 (c161 hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c366 : Cut (flags t) 133140 169083912 := propagate (add 41 (c362 h st hn) (add 1 (c90 h st) (add 9 (c92 h st) (add 26 (c15 h) (add 19 (c363 h st) (add 33 (c365 h st hn) (add 34 (c300 h) (add 12 (c226 h) (add 13 (c34 h) (add 6 (c33 h) (add 5 (c122 h st) (add 0 (c220 hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c367 : Cut (flags t) 8590067828 34870280 := propagate (add 41 (c362 h st hn) (add 1 (c90 h st) (add 9 (c92 h st) (add 13 (c2 h) (add 34 (c305 h) (add 27 (c366 h st hn) (add 19 (c209 h) (add 26 (c266 h) (add 0 (c234 hn) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c368 : Cut (flags t) 8724818004 17214740010 := propagate (add 41 (c362 h st hn) (add 26 (c247 hn) (add 0 (c165 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c369 : Cut (flags t) 8590067796 34870280 := propagate (add 1 (c90 h st) (add 9 (c92 h st) (add 13 (c2 h) (add 34 (c305 h) (add 27 (c366 h st hn) (add 5 (c367 h st hn) (add 19 (c122 h st) (add 0 (c368 h st hn) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c370 : Cut (flags t) 16 64 := propagate (add 5 (c68 h st) (add 0 (c114 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c371 : Cut (flags t) 8589936660 34607144 := propagate (add 1 (c90 h st) (add 17 (c93 h st) (add 6 (c370 h st) (add 10 (c116 h st) (add 13 (c119 h st) (add 18 (c369 h st hn) (add 0 (c125 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c372 : Cut (flags t) 8589936660 34608136 := propagate (add 5 (c371 h st hn) (add 1 (c90 h st) (add 17 (c93 h st) (add 9 (c92 h st) (add 6 (c370 h st) (add 13 (c2 h) (add 18 (c369 h st hn) (add 34 (c305 h) (add 27 (c148 h) (add 0 (c239 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c373 : Cut (flags t) 8589936660 34607112 := propagate (add 1 (c90 h st) (add 17 (c93 h st) (add 6 (c370 h st) (add 5 (c371 h st hn) (add 19 (c209 h) (add 10 (c372 h st hn) (add 26 (c208 h) (add 18 (c45 h) (add 27 (c196 h) (add 13 (c221 h) (add 34 (c300 h) (add 0 (c166 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c374 : Cut (flags t) 8590068788 17314091008 := propagate (add 19 (c209 h) (add 6 (c370 h st) (add 26 (c208 h) (add 13 (c166 h) (add 0 (c221 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c375 : Cut (flags t) 8589936692 33558536 := propagate (add 1 (c90 h st) (add 17 (c93 h st) (add 6 (c370 h st) (add 20 (c373 h st hn) (add 27 (c41 h) (add 34 (c281 h) (add 9 (c92 h st) (add 10 (c374 h st) (add 13 (c2 h) (add 26 (c15 h) (add 0 (c229 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c376 : Cut (flags t) 8589936660 33558536 := propagate (add 1 (c90 h st) (add 17 (c93 h st) (add 6 (c370 h st) (add 20 (c373 h st hn) (add 27 (c41 h) (add 5 (c375 h st hn) (add 10 (c116 h st) (add 13 (c119 h st) (add 19 (c363 h st) (add 0 (c122 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c377 : Cut (flags t) 8589936660 33554440 := propagate (add 1 (c90 h st) (add 12 (c376 h st hn) (add 26 (c96 h st) (add 0 (c226 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c378 : Cut (flags t) 1054740 33554440 := propagate (add 33 (c377 h st hn) (add 1 (c90 h st) (add 17 (c93 h st) (add 6 (c370 h st) (add 34 (c281 h) (add 27 (c41 h) (add 0 (c111 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c379 : Cut (flags t) 14356 17213424680 := propagate (add 41 (c362 h st hn) (add 1 (c90 h st) (add 26 (c96 h st) (add 17 (c93 h st) (add 33 (c377 h st hn) (add 20 (c378 h st hn) (add 27 (c364 h st hn) (add 19 (c203 h) (add 9 (c92 h st) (add 6 (c370 h st) (add 18 (c202 h) (add 0 (c199 hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c380 : Cut (flags t) 6164 17213424680 := propagate (add 41 (c362 h st hn) (add 1 (c90 h st) (add 26 (c96 h st) (add 17 (c93 h st) (add 33 (c377 h st hn) (add 20 (c378 h st hn) (add 27 (c364 h st hn) (add 19 (c203 h) (add 9 (c92 h st) (add 6 (c370 h st) (add 13 (c379 h st hn) (add 18 (c200 h) (add 0 (c197 hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c381 : Cut (flags t) 6164 17213423656 := propagate (add 41 (c362 h st hn) (add 1 (c90 h st) (add 26 (c96 h st) (add 17 (c93 h st) (add 33 (c377 h st hn) (add 20 (c378 h st hn) (add 27 (c364 h st hn) (add 19 (c203 h) (add 6 (c370 h st) (add 10 (c380 h st hn) (add 13 (c118 h st) (add 0 (c133 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c382 : Cut (flags t) 201330784 0 := propagate (add 13 (c60 h) (add 0 (c69 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c383 : Cut (flags t) 6164 33554440 := propagate (add 41 (c362 h st hn) (add 33 (c377 h st hn) (add 1 (c90 h st) (add 17 (c93 h st) (add 9 (c92 h st) (add 6 (c370 h st) (add 26 (c96 h st) (add 20 (c378 h st hn) (add 27 (c364 h st hn) (add 19 (c203 h) (add 5 (c382 h st) (add 34 (c381 h st hn) (add 13 (c56 h) (add 18 (c297 h) (add 10 (c118 h st) (add 0 (c295 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c384 : Cut (flags t) 133140 8589939240 := propagate (add 41 (c362 h st hn) (add 1 (c90 h st) (add 6 (c370 h st) (add 19 (c26 h) (add 10 (c116 h st) (add 26 (c132 h st) (add 0 (c165 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c385 : Cut (flags t) 67110932 33555464 := propagate (add 12 (c383 h st hn) (add 33 (c377 h st hn) (add 1 (c90 h st) (add 9 (c92 h st) (add 17 (c93 h st) (add 5 (c384 h st hn) (add 19 (c39 h) (add 18 (c172 h) (add 6 (c370 h st) (add 13 (c2 h) (add 34 (c56 h) (add 27 (c198 h) (add 20 (c366 h st hn) (add 0 (c138 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c386 : Cut (flags t) 67119124 33554440 := propagate (add 41 (c362 h st hn) (add 1 (c90 h st) (add 17 (c93 h st) (add 9 (c92 h st) (add 33 (c377 h st hn) (add 12 (c383 h st hn) (add 5 (c384 h st hn) (add 6 (c370 h st) (add 10 (c385 h st hn) (add 27 (c196 h) (add 19 (c39 h) (add 18 (c172 h) (add 34 (c56 h) (add 20 (c138 h st) (add 0 (c162 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c387 : Cut (flags t) 67110932 33554440 := propagate (add 1 (c90 h st) (add 9 (c92 h st) (add 17 (c93 h st) (add 33 (c377 h st hn) (add 12 (c383 h st hn) (add 5 (c384 h st hn) (add 6 (c370 h st) (add 19 (c39 h) (add 10 (c385 h st hn) (add 27 (c196 h) (add 13 (c386 h st hn) (add 20 (c74 h st) (add 34 (c166 h) (add 0 (c281 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c388 : Cut (flags t) 2068 33554440 := propagate (add 41 (c362 h st hn) (add 1 (c90 h st) (add 9 (c92 h st) (add 6 (c370 h st) (add 17 (c93 h st) (add 33 (c377 h st hn) (add 12 (c383 h st hn) (add 5 (c384 h st hn) (add 26 (c387 h st hn) (add 19 (c29 h) (add 27 (c104 h st) (add 13 (c106 h st) (add 20 (c41 h) (add 0 (c71 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c389 : Cut (flags t) 134882356 8623491072 := propagate (add 6 (c370 h st) (add 34 (c293 h) (add 18 (c187 h) (add 0 (c21 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c390 : Cut (flags t) 20 100667400 := propagate (add 41 (c362 h st hn) (add 1 (c90 h st) (add 11 (c388 h st hn) (add 6 (c370 h st) (add 9 (c92 h st) (add 10 (c0 h) (add 5 (c116 h st) (add 33 (c219 h) (add 13 (c3 h) (add 19 (c29 h) (add 17 (c107 h st) (add 27 (c389 h st) (add 34 (c274 h) (add 18 (c21 h) (add 20 (c148 h) (add 0 (c308 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c391 : Cut (flags t) 131092 25937577984 := propagate (add 6 (c370 h st) (add 18 (c21 h) (add 20 (c148 h) (add 0 (c308 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c392 : Cut (flags t) 131092 33558536 := propagate (add 41 (c362 h st hn) (add 26 (c390 h st hn) (add 1 (c90 h st) (add 11 (c388 h st hn) (add 6 (c370 h st) (add 9 (c92 h st) (add 10 (c0 h) (add 5 (c116 h st) (add 33 (c219 h) (add 13 (c3 h) (add 19 (c39 h) (add 27 (c196 h) (add 34 (c391 h st) (add 20 (c281 h) (add 18 (c279 h) (add 0 (c278 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c393 : Cut (flags t) 17247511668 8624937482 := propagate (add 41 (c362 h st hn) (add 27 (c280 hn) (add 0 (c298 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c394 : Cut (flags t) 20 33558536 := propagate (add 11 (c388 h st hn) (add 1 (c90 h st) (add 9 (c92 h st) (add 6 (c370 h st) (add 13 (c3 h) (add 10 (c0 h) (add 5 (c116 h st) (add 33 (c219 h) (add 26 (c390 h st hn) (add 17 (c392 h st hn) (add 18 (c164 h) (add 34 (c21 h) (add 20 (c281 h) (add 19 (c10 h) (add 0 (c393 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c395 : Cut (flags t) 67108916 33554440 := propagate (add 6 (c370 h st) (add 12 (c394 h st hn) (add 13 (c69 h st) (add 11 (c388 h st hn) (add 1 (c90 h st) (add 9 (c92 h st) (add 27 (c382 h st) (add 10 (c223 h) (add 17 (c13 h) (add 18 (c241 h) (add 19 (c39 h) (add 20 (c72 h st) (add 34 (c281 h) (add 0 (c230 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c396 : Cut (flags t) 52 17213424648 := propagate (add 41 (c362 h st hn) (add 12 (c394 h st hn) (add 6 (c370 h st) (add 13 (c69 h st) (add 1 (c90 h st) (add 26 (c395 h st hn) (add 17 (c97 h st) (add 27 (c15 h) (add 20 (c189 h) (add 19 (c70 h st) (add 11 (c388 h st hn) (add 9 (c92 h st) (add 18 (c241 h) (add 33 (c21 h) (add 0 (c236 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c397 : Cut (flags t) 17314230388 102501898 := propagate (add 41 (c362 h st hn) (add 33 (c291 hn) (add 0 (c300 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c398 : Cut (flags t) 52 33555464 := propagate (add 1 (c90 h st) (add 12 (c394 h st hn) (add 26 (c395 h st hn) (add 17 (c97 h st) (add 6 (c370 h st) (add 13 (c69 h st) (add 11 (c388 h st hn) (add 9 (c92 h st) (add 27 (c15 h) (add 18 (c241 h) (add 20 (c189 h) (add 19 (c70 h st) (add 34 (c396 h st hn) (add 0 (c397 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c399 : Cut (flags t) 17179869236 33554440 := propagate (add 10 (c398 h st hn) (add 1 (c90 h st) (add 12 (c394 h st hn) (add 26 (c395 h st hn) (add 17 (c97 h st) (add 6 (c370 h st) (add 13 (c69 h st) (add 27 (c274 h) (add 0 (c292 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c400 : Cut (flags t) 52 33554440 := propagate (add 12 (c394 h st hn) (add 11 (c388 h st hn) (add 1 (c90 h st) (add 6 (c370 h st) (add 13 (c69 h st) (add 26 (c395 h st hn) (add 17 (c97 h st) (add 10 (c398 h st hn) (add 34 (c399 h st hn) (add 33 (c159 h) (add 20 (c211 h) (add 27 (c237 h) (add 19 (c209 h) (add 0 (c75 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c401 : Cut (flags t) 8724295764 17281846826 := propagate (add 41 (c362 h st hn) (add 19 (c235 hn) (add 0 (c251 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c402 : Cut (flags t) 20 17280532488 := propagate (add 41 (c362 h st hn) (add 1 (c90 h st) (add 12 (c394 h st hn) (add 17 (c97 h st) (add 11 (c388 h st hn) (add 9 (c92 h st) (add 5 (c400 h st hn) (add 6 (c370 h st) (add 10 (c131 h st) (add 13 (c1 h) (add 27 (c15 h) (add 20 (c189 h) (add 18 (c241 h) (add 33 (c159 h) (add 0 (c401 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c403 : Cut (flags t) 25904164884 262144 := propagate (add 20 (c189 h) (add 6 (c370 h st) (add 19 (c300 h) (add 0 (c306 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c404 : Cut (flags t) 20 100663304 := propagate (add 41 (c362 h st hn) (add 5 (c400 h st hn) (add 12 (c394 h st hn) (add 11 (c388 h st hn) (add 1 (c90 h st) (add 9 (c92 h st) (add 6 (c370 h st) (add 17 (c97 h st) (add 10 (c131 h st) (add 27 (c15 h) (add 13 (c1 h) (add 18 (c241 h) (add 34 (c402 h st hn) (add 33 (c403 h st) (add 19 (c294 h) (add 0 (c28 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c405 : Cut (flags t) 17314218004 33555464 := propagate (add 41 (c362 h st hn) (add 6 (c370 h st) (add 20 (c281 h) (add 1 (c90 h st) (add 11 (c388 h st hn) (add 9 (c92 h st) (add 18 (c241 h) (add 13 (c1 h) (add 26 (c404 h st hn) (add 5 (c400 h st hn) (add 12 (c394 h st hn) (add 19 (c203 h) (add 33 (c62 h) (add 0 (c296 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c406 : Cut (flags t) 17180000276 33555464 := propagate (add 41 (c362 h st hn) (add 1 (c90 h st) (add 11 (c388 h st hn) (add 9 (c92 h st) (add 18 (c241 h) (add 26 (c404 h st hn) (add 5 (c400 h st hn) (add 6 (c370 h st) (add 20 (c281 h) (add 27 (c405 h st hn) (add 33 (c277 h) (add 19 (c224 h) (add 0 (c300 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c407 : Cut (flags t) 8657186900 17215262250 := propagate (add 41 (c362 h st hn) (add 27 (c267 hn) (add 0 (c222 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c408 : Cut (flags t) 131092 33555464 := propagate (add 26 (c404 h st hn) (add 5 (c400 h st hn) (add 12 (c394 h st hn) (add 11 (c388 h st hn) (add 1 (c90 h st) (add 9 (c92 h st) (add 6 (c370 h st) (add 13 (c1 h) (add 18 (c241 h) (add 34 (c406 h st hn) (add 33 (c159 h) (add 20 (c230 h) (add 19 (c224 h) (add 0 (c407 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c409 : Cut (flags t) 131092 33554440 := propagate (add 26 (c404 h st hn) (add 5 (c400 h st hn) (add 12 (c394 h st hn) (add 11 (c388 h st hn) (add 6 (c370 h st) (add 10 (c408 h st hn) (add 13 (c223 h) (add 19 (c287 h) (add 0 (c121 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c410 : Cut (flags t) 1044 33554440 := propagate (add 1 (c90 h st) (add 11 (c388 h st hn) (add 9 (c92 h st) (add 17 (c409 h st hn) (add 18 (c164 h) (add 26 (c404 h st hn) (add 12 (c394 h st hn) (add 6 (c370 h st) (add 33 (c225 h) (add 19 (c287 h) (add 34 (c21 h) (add 20 (c10 h) (add 0 (c281 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c411 : Cut (flags t) 1056788 264192 := propagate (add 6 (c370 h st) (add 34 (c281 h) (add 0 (c230 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c412 : Cut (flags t) 8791797844 34999850 := propagate (add 41 (c362 h st hn) (add 34 (c270 hn) (add 0 (c62 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c413 : Cut (flags t) 20 33554440 := propagate (add 6 (c370 h st) (add 1 (c90 h st) (add 9 (c92 h st) (add 11 (c388 h st hn) (add 12 (c394 h st hn) (add 5 (c400 h st hn) (add 26 (c404 h st hn) (add 17 (c409 h st hn) (add 18 (c164 h) (add 10 (c410 h st hn) (add 13 (c1 h) (add 27 (c13 h) (add 20 (c411 h st) (add 19 (c10 h) (add 33 (c110 h st) (add 0 (c412 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c414 : Cut (flags t) 20 33554432 := propagate (add 6 (c370 h st) (add 3 (c413 h st hn) (add 5 (c113 h st) (add 0 (c163 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c415 : Cut (flags t) 4 33554432 := propagate (add 4 (c414 h st hn) (add 3 (c76 h st) (add 0 (c91 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c416 : Cut (flags t) 96 33685520 := propagate (add 2 (c415 h st hn) (add 3 (c76 h st) (add 10 (c338 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 11 (c95 h st) (add 26 (c12 h) (add 27 (c13 h) (add 12 (c0 h) (add 0 (c382 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c417 : Cut (flags t) 67113056 33554448 := propagate (add 2 (c415 h st hn) (add 3 (c76 h st) (add 17 (c416 h st hn) (add 18 (c201 h) (add 10 (c338 h st) (add 11 (c79 h st) (add 1 (c80 h st) (add 13 (c69 h st) (add 27 (c382 h st) (add 0 (c103 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c418 : Cut (flags t) 67108960 33554448 := propagate (add 41 (c362 h st hn) (add 2 (c415 h st hn) (add 3 (c76 h st) (add 17 (c416 h st hn) (add 18 (c201 h) (add 10 (c338 h st) (add 11 (c79 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 12 (c417 h st hn) (add 13 (c2 h) (add 19 (c165 h) (add 20 (c88 h st) (add 33 (c89 h st) (add 27 (c206 h) (add 34 (c302 h) (add 0 (c228 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c419 : Cut (flags t) 8724818016 101979678 := propagate (add 41 (c362 h st hn) (add 34 (c248 hn) (add 0 (c305 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c420 : Cut (flags t) 96 33554448 := propagate (add 2 (c415 h st hn) (add 3 (c76 h st) (add 10 (c338 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 17 (c416 h st hn) (add 18 (c201 h) (add 11 (c79 h st) (add 26 (c418 h st hn) (add 12 (c98 h st) (add 27 (c15 h) (add 13 (c2 h) (add 20 (c189 h) (add 19 (c9 h) (add 33 (c108 h st) (add 0 (c419 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c421 : Cut (flags t) 2112 100663312 := propagate (add 41 (c362 h st hn) (add 2 (c415 h st hn) (add 3 (c76 h st) (add 1 (c80 h st) (add 17 (c95 h st) (add 18 (c201 h) (add 5 (c420 h st hn) (add 10 (c338 h st) (add 9 (c150 h) (add 12 (c98 h st) (add 19 (c25 h) (add 27 (c15 h) (add 13 (c2 h) (add 33 (c27 h) (add 20 (c189 h) (add 34 (c305 h) (add 0 (c245 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c422 : Cut (flags t) 67239936 8589940256 := propagate (add 41 (c362 h st hn) (add 19 (c165 h) (add 0 (c26 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c423 : Cut (flags t) 2112 33554448 := propagate (add 5 (c420 h st hn) (add 2 (c415 h st hn) (add 3 (c76 h st) (add 10 (c338 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 17 (c95 h st) (add 18 (c201 h) (add 26 (c421 h st hn) (add 33 (c227 h) (add 12 (c422 h st hn) (add 19 (c153 h) (add 0 (c87 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c424 : Cut (flags t) 64 8623489040 := propagate (add 2 (c415 h st hn) (add 1 (c80 h st) (add 5 (c420 h st hn) (add 9 (c150 h) (add 3 (c76 h st) (add 10 (c338 h st) (add 11 (c423 h st hn) (add 12 (c0 h) (add 19 (c153 h) (add 13 (c1 h) (add 18 (c19 h) (add 34 (c159 h) (add 17 (c201 h) (add 27 (c13 h) (add 20 (c8 h) (add 0 (c299 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c425 : Cut (flags t) 64 33554448 := propagate (add 2 (c415 h st hn) (add 3 (c76 h st) (add 10 (c338 h st) (add 5 (c420 h st hn) (add 11 (c423 h st hn) (add 33 (c424 h st hn) (add 26 (c227 h) (add 17 (c12 h) (add 18 (c201 h) (add 0 (c79 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c426 : Cut (flags t) 131072 2068 := propagate (add 3 (c76 h st) (add 10 (c338 h st) (add 18 (c201 h) (add 0 (c79 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c427 : Cut (flags t) 0 33556496 := propagate (add 6 (c425 h st hn) (add 5 (c68 h st) (add 2 (c415 h st hn) (add 3 (c76 h st) (add 10 (c338 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 13 (c1 h) (add 12 (c0 h) (add 19 (c153 h) (add 17 (c426 h st) (add 26 (c12 h) (add 27 (c13 h) (add 20 (c8 h) (add 18 (c6 h) (add 33 (c227 h) (add 34 (c299 h) (add 0 (c159 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c428 : Cut (flags t) 6144 262196 := propagate (add 3 (c76 h st) (add 1 (c80 h st) (add 19 (c153 h) (add 0 (c87 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c429 : Cut (flags t) 0 33554448 := propagate (add 41 (c362 h st hn) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 3 (c76 h st) (add 10 (c338 h st) (add 6 (c425 h st hn) (add 5 (c68 h st) (add 11 (c427 h st hn) (add 17 (c95 h st) (add 18 (c201 h) (add 12 (c428 h st) (add 13 (c2 h) (add 19 (c123 h st) (add 26 (c165 h) (add 33 (c108 h st) (add 27 (c15 h) (add 34 (c305 h) (add 20 (c189 h) (add 0 (c244 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c430 : Cut (flags t) 8589936640 100929576 := propagate (add 41 (c362 h st hn) (add 2 (c415 h st hn) (add 10 (c338 h st) (add 17 (c12 h) (add 27 (c15 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 13 (c2 h) (add 19 (c25 h) (add 34 (c56 h) (add 20 (c189 h) (add 0 (c246 hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c431 : Cut (flags t) 6144 100925480 := propagate (add 2 (c415 h st hn) (add 10 (c338 h st) (add 17 (c12 h) (add 27 (c15 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 19 (c153 h) (add 20 (c9 h) (add 13 (c143 h st) (add 0 (c252 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c432 : Cut (flags t) 2048 100925480 := propagate (add 41 (c362 h st hn) (add 12 (c431 h st hn) (add 33 (c27 h) (add 0 (c430 h st hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c433 : Cut (flags t) 8589936640 100925448 := propagate (add 41 (c362 h st hn) (add 5 (c432 h st hn) (add 2 (c415 h st hn) (add 10 (c338 h st) (add 17 (c12 h) (add 27 (c15 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 19 (c215 h) (add 12 (c54 h) (add 13 (c2 h) (add 34 (c56 h) (add 20 (c189 h) (add 0 (c249 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c434 : Cut (flags t) 2048 100929544 := propagate (add 41 (c362 h st hn) (add 33 (c433 h st hn) (add 5 (c432 h st hn) (add 2 (c415 h st hn) (add 10 (c338 h st) (add 17 (c12 h) (add 27 (c15 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 13 (c2 h) (add 19 (c29 h) (add 34 (c56 h) (add 20 (c189 h) (add 0 (c185 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c435 : Cut (flags t) 2048 100925448 := propagate (add 2 (c415 h st hn) (add 10 (c338 h st) (add 17 (c12 h) (add 27 (c15 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 5 (c432 h st hn) (add 12 (c434 h st hn) (add 13 (c69 h st) (add 20 (c189 h) (add 19 (c9 h) (add 0 (c70 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c436 : Cut (flags t) 134617136 67108864 := propagate (add 6 (c370 h st) (add 13 (c69 h st) (add 33 (c54 h) (add 20 (c189 h) (add 19 (c151 h) (add 0 (c70 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c437 : Cut (flags t) 526368 100663304 := propagate (add 41 (c362 h st hn) (add 2 (c415 h st hn) (add 10 (c338 h st) (add 17 (c12 h) (add 27 (c15 h) (add 1 (c80 h st) (add 9 (c150 h) (add 4 (c429 h st hn) (add 18 (c435 h st hn) (add 12 (c436 h st) (add 13 (c2 h) (add 20 (c189 h) (add 6 (c370 h st) (add 34 (c56 h) (add 33 (c55 h) (add 0 (c188 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c438 : Cut (flags t) 2080 100663304 := propagate (add 41 (c362 h st hn) (add 18 (c435 h st hn) (add 2 (c415 h st hn) (add 10 (c338 h st) (add 17 (c12 h) (add 27 (c15 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 12 (c436 h st) (add 13 (c2 h) (add 34 (c56 h) (add 20 (c189 h) (add 19 (c437 h st hn) (add 33 (c172 h) (add 0 (c238 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c439 : Cut (flags t) 2048 100667400 := propagate (add 5 (c438 h st hn) (add 18 (c435 h st hn) (add 2 (c415 h st hn) (add 10 (c338 h st) (add 17 (c12 h) (add 27 (c15 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 13 (c2 h) (add 20 (c125 h st) (add 0 (c189 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c440 : Cut (flags t) 2048 100663304 := propagate (add 2 (c415 h st hn) (add 10 (c338 h st) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 27 (c15 h) (add 17 (c12 h) (add 5 (c438 h st hn) (add 12 (c439 h st hn) (add 19 (c153 h) (add 20 (c141 h st) (add 13 (c189 h) (add 0 (c252 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c441 : Cut (flags t) 68294736 25938109998 := propagate (add 41 (c362 h st hn) (add 18 (c167 hn) (add 0 (c171 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c442 : Cut (flags t) 68294736 25938101806 := propagate (add 41 (c362 h st hn) (add 13 (c441 h st hn) (add 18 (c143 h st) (add 0 (c173 hn) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c443 : Cut (flags t) 6144 33554472 := propagate (add 41 (c362 h st hn) (add 26 (c440 h st hn) (add 2 (c415 h st hn) (add 10 (c338 h st) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 19 (c153 h) (add 33 (c226 h) (add 17 (c83 h st) (add 20 (c141 h st) (add 27 (c206 h) (add 34 (c277 h) (add 0 (c442 h st hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c444 : Cut (flags t) 133120 33554472 := propagate (add 2 (c415 h st hn) (add 1 (c80 h st) (add 10 (c338 h st) (add 9 (c150 h) (add 12 (c443 h st hn) (add 13 (c2 h) (add 26 (c440 h st hn) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 19 (c165 h) (add 0 (c122 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c445 : Cut (flags t) 2048 34078760 := propagate (add 2 (c415 h st hn) (add 1 (c80 h st) (add 17 (c444 h st hn) (add 18 (c82 h st) (add 10 (c338 h st) (add 27 (c13 h) (add 9 (c150 h) (add 12 (c443 h st hn) (add 13 (c2 h) (add 26 (c440 h st hn) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 33 (c172 h) (add 20 (c141 h st) (add 0 (c272 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c446 : Cut (flags t) 202123344 25803494958 := propagate (add 41 (c362 h st hn) (add 20 (c207 hn) (add 0 (c204 hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c447 : Cut (flags t) 2048 33554472 := propagate (add 26 (c440 h st hn) (add 2 (c415 h st hn) (add 10 (c338 h st) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 12 (c443 h st hn) (add 13 (c2 h) (add 34 (c56 h) (add 17 (c444 h st hn) (add 27 (c13 h) (add 18 (c82 h st) (add 19 (c445 h st hn) (add 33 (c271 h) (add 0 (c446 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c448 : Cut (flags t) 526336 33558536 := propagate (add 41 (c362 h st hn) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 10 (c338 h st) (add 9 (c150 h) (add 13 (c2 h) (add 34 (c56 h) (add 5 (c447 h st hn) (add 26 (c440 h st hn) (add 17 (c165 h) (add 27 (c13 h) (add 18 (c82 h st) (add 20 (c61 h) (add 33 (c55 h) (add 0 (c205 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c449 : Cut (flags t) 201326592 786436 := propagate (add 1 (c80 h st) (add 9 (c150 h) (add 17 (c6 h) (add 20 (c9 h) (add 0 (c206 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c450 : Cut (flags t) 201336864 34082816 := propagate (add 4 (c429 h st hn) (add 6 (c370 h st) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 18 (c449 h st) (add 33 (c172 h) (add 20 (c272 h) (add 17 (c268 h) (add 0 (c8 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c451 : Cut (flags t) 8657184800 168296448 := propagate (add 4 (c429 h st hn) (add 6 (c370 h st) (add 34 (c56 h) (add 2 (c415 h st hn) (add 18 (c215 h) (add 20 (c231 h) (add 0 (c148 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c452 : Cut (flags t) 2048 33558536 := propagate (add 41 (c362 h st hn) (add 5 (c447 h st hn) (add 26 (c440 h st hn) (add 2 (c415 h st hn) (add 10 (c338 h st) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 13 (c2 h) (add 34 (c56 h) (add 19 (c448 h st hn) (add 27 (c450 h st hn) (add 17 (c13 h) (add 33 (c451 h st hn) (add 18 (c172 h) (add 20 (c9 h) (add 0 (c168 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c453 : Cut (flags t) 68302960 25938101774 := propagate (add 41 (c362 h st hn) (add 18 (c169 hn) (add 0 (c174 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c454 : Cut (flags t) 2048 34078728 := propagate (add 2 (c415 h st hn) (add 10 (c338 h st) (add 26 (c440 h st hn) (add 5 (c447 h st hn) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 12 (c452 h st hn) (add 27 (c382 h st) (add 17 (c13 h) (add 13 (c69 h st) (add 34 (c56 h) (add 33 (c54 h) (add 1 (c80 h st) (add 9 (c150 h) (add 20 (c72 h st) (add 0 (c453 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c455 : Cut (flags t) 536672 0 := propagate (add 20 (c70 h st) (add 0 (c59 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c456 : Cut (flags t) 2048 33554440 := propagate (add 4 (c429 h st hn) (add 6 (c370 h st) (add 5 (c447 h st hn) (add 12 (c452 h st hn) (add 13 (c69 h st) (add 19 (c454 h st hn) (add 0 (c455 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c457 : Cut (flags t) 524288 33554440 := propagate (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 10 (c338 h st) (add 11 (c456 h st hn) (add 12 (c0 h) (add 13 (c1 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 5 (c153 h) (add 0 (c455 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c458 : Cut (flags t) 68157472 8623489032 := propagate (add 41 (c362 h st hn) (add 2 (c415 h st hn) (add 10 (c338 h st) (add 1 (c80 h st) (add 9 (c150 h) (add 11 (c456 h st hn) (add 12 (c0 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 27 (c382 h st) (add 17 (c13 h) (add 19 (c457 h st hn) (add 13 (c1 h) (add 34 (c159 h) (add 18 (c57 h) (add 0 (c282 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c459 : Cut (flags t) 68157472 33554440 := propagate (add 19 (c457 h st hn) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 10 (c338 h st) (add 11 (c456 h st hn) (add 12 (c0 h) (add 13 (c1 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 27 (c382 h st) (add 17 (c13 h) (add 33 (c458 h st hn) (add 18 (c215 h) (add 0 (c233 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c460 : Cut (flags t) 1048608 33554440 := propagate (add 2 (c415 h st hn) (add 1 (c80 h st) (add 10 (c338 h st) (add 9 (c150 h) (add 11 (c456 h st hn) (add 13 (c1 h) (add 26 (c459 h st hn) (add 27 (c15 h) (add 17 (c12 h) (add 0 (c189 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c461 : Cut (flags t) 32 100663304 := propagate (add 41 (c362 h st hn) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 19 (c457 h st hn) (add 20 (c460 h st hn) (add 17 (c8 h) (add 18 (c9 h) (add 10 (c338 h st) (add 11 (c456 h st hn) (add 12 (c0 h) (add 13 (c1 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 27 (c15 h) (add 33 (c151 h) (add 34 (c304 h) (add 0 (c242 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c462 : Cut (flags t) 32 33554440 := propagate (add 19 (c457 h st hn) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 10 (c338 h st) (add 11 (c456 h st hn) (add 12 (c0 h) (add 13 (c1 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 20 (c460 h st hn) (add 26 (c461 h st hn) (add 27 (c382 h st) (add 0 (c72 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c463 : Cut (flags t) 67108864 168820744 := propagate (add 41 (c362 h st hn) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 19 (c457 h st hn) (add 18 (c9 h) (add 5 (c462 h st hn) (add 4 (c429 h st hn) (add 10 (c338 h st) (add 11 (c456 h st hn) (add 12 (c0 h) (add 6 (c370 h st) (add 17 (c142 h st) (add 13 (c1 h) (add 34 (c148 h) (add 33 (c301 h) (add 0 (c277 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c464 : Cut (flags t) 67108864 34603016 := propagate (add 41 (c362 h st hn) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 19 (c457 h st hn) (add 18 (c9 h) (add 5 (c462 h st hn) (add 4 (c429 h st hn) (add 10 (c338 h st) (add 11 (c456 h st hn) (add 12 (c0 h) (add 6 (c370 h st) (add 17 (c142 h st) (add 13 (c1 h) (add 27 (c463 h st hn) (add 33 (c269 h) (add 0 (c145 h st) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c465 : Cut (flags t) 0 34603016 := propagate (add 41 (c362 h st hn) (add 5 (c462 h st hn) (add 19 (c457 h st hn) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 10 (c338 h st) (add 11 (c456 h st hn) (add 12 (c0 h) (add 13 (c1 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 17 (c142 h st) (add 18 (c9 h) (add 26 (c464 h st hn) (add 27 (c15 h) (add 33 (c28 h) (add 34 (c304 h) (add 0 (c240 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c466 : Cut (flags t) 0 100663304 := propagate (add 20 (c465 h st hn) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 10 (c338 h st) (add 9 (c150 h) (add 11 (c456 h st hn) (add 13 (c1 h) (add 27 (c15 h) (add 17 (c12 h) (add 0 (c189 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c467 : Cut (flags t) 134217728 33554440 := propagate (add 26 (c466 h st hn) (add 20 (c465 h st hn) (add 19 (c457 h st hn) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 10 (c338 h st) (add 11 (c456 h st hn) (add 12 (c0 h) (add 13 (c1 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 18 (c449 h st) (add 34 (c299 h) (add 33 (c273 h) (add 0 (c159 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c468 : Cut (flags t) 0 8623489032 := propagate (add 41 (c362 h st hn) (add 27 (c467 h st hn) (add 5 (c462 h st hn) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 10 (c338 h st) (add 11 (c456 h st hn) (add 12 (c0 h) (add 13 (c1 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 34 (c159 h) (add 0 (c277 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c469 : Cut (flags t) 0 33554440 := propagate (add 41 (c362 h st hn) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 10 (c338 h st) (add 11 (c456 h st hn) (add 13 (c1 h) (add 12 (c0 h) (add 19 (c457 h st hn) (add 5 (c462 h st hn) (add 20 (c465 h st hn) (add 26 (c466 h st hn) (add 27 (c467 h st hn) (add 17 (c13 h) (add 33 (c468 h st hn) (add 34 (c303 h) (add 18 (c230 h) (add 0 (c232 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c470 : Cut (flags t) 8589946880 167772160 := propagate (add 4 (c429 h st hn) (add 6 (c370 h st) (add 3 (c469 h st hn) (add 5 (c113 h st) (add 19 (c455 h st) (add 2 (c415 h st hn) (add 18 (c215 h) (add 11 (c54 h) (add 10 (c77 h st) (add 26 (c147 h) (add 17 (c43 h) (add 20 (c72 h st) (add 0 (c170 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c471 : Cut (flags t) 12288 167774208 := propagate (add 33 (c470 h st hn) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 3 (c469 h st hn) (add 5 (c113 h st) (add 19 (c455 h st) (add 10 (c77 h st) (add 34 (c159 h) (add 26 (c147 h) (add 20 (c72 h st) (add 17 (c170 h) (add 18 (c57 h) (add 0 (c78 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c472 : Cut (flags t) 12288 167772160 := propagate (add 3 (c469 h st hn) (add 5 (c113 h st) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 19 (c455 h st) (add 33 (c470 h st hn) (add 11 (c471 h st hn) (add 20 (c140 h st) (add 18 (c86 h st) (add 17 (c83 h st) (add 26 (c151 h) (add 0 (c174 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c473 : Cut (flags t) 1056768 8757706752 := propagate (add 4 (c429 h st hn) (add 6 (c370 h st) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 12 (c472 h st hn) (add 3 (c469 h st hn) (add 5 (c113 h st) (add 10 (c115 h st) (add 11 (c0 h) (add 34 (c56 h) (add 17 (c170 h) (add 19 (c120 h st) (add 18 (c152 h) (add 0 (c155 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c474 : Cut (flags t) 270336 168820736 := propagate (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 12 (c472 h st hn) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 3 (c469 h st hn) (add 5 (c113 h st) (add 10 (c115 h st) (add 11 (c0 h) (add 19 (c140 h st) (add 17 (c124 h st) (add 26 (c16 h) (add 0 (c85 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c475 : Cut (flags t) 8192 8757706752 := propagate (add 41 (c362 h st hn) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 12 (c472 h st hn) (add 3 (c469 h st hn) (add 5 (c113 h st) (add 10 (c115 h st) (add 11 (c0 h) (add 34 (c56 h) (add 20 (c473 h st hn) (add 19 (c140 h st) (add 18 (c474 h st hn) (add 17 (c7 h) (add 26 (c51 h) (add 0 (c149 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c476 : Cut (flags t) 8590600312 17348957702 := propagate (add 41 (c362 h st hn) (add 26 (c210 hn) (add 0 (c51 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c477 : Cut (flags t) 8192 168820736 := propagate (add 33 (c475 h st hn) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 12 (c472 h st hn) (add 3 (c469 h st hn) (add 5 (c113 h st) (add 10 (c115 h st) (add 11 (c0 h) (add 34 (c56 h) (add 19 (c140 h st) (add 18 (c474 h st hn) (add 17 (c7 h) (add 0 (c476 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c478 : Cut (flags t) 8192 167772160 := propagate (add 3 (c469 h st hn) (add 5 (c113 h st) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 12 (c472 h st hn) (add 10 (c115 h st) (add 11 (c0 h) (add 33 (c475 h st hn) (add 20 (c477 h st hn) (add 17 (c170 h) (add 19 (c120 h st) (add 0 (c212 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c479 : Cut (flags t) 8590993408 33554432 := propagate (add 27 (c478 h st hn) (add 3 (c469 h st hn) (add 5 (c113 h st) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 17 (c53 h) (add 18 (c253 h) (add 0 (c82 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c480 : Cut (flags t) 8589944832 33554432 := propagate (add 27 (c478 h st hn) (add 3 (c469 h st hn) (add 5 (c113 h st) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 20 (c479 h st hn) (add 19 (c140 h st) (add 17 (c186 h) (add 0 (c250 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c481 : Cut (flags t) 134883448 8590988288 := propagate (add 41 (c362 h st hn) (add 18 (c129 h st) (add 0 (c124 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c482 : Cut (flags t) 8192 34607104 := propagate (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 3 (c469 h st hn) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 27 (c478 h st hn) (add 10 (c52 h) (add 11 (c0 h) (add 33 (c480 h st hn) (add 5 (c113 h st) (add 19 (c140 h st) (add 17 (c186 h) (add 0 (c481 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c483 : Cut (flags t) 8192 33558528 := propagate (add 3 (c469 h st hn) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 27 (c478 h st hn) (add 10 (c52 h) (add 5 (c113 h st) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 11 (c0 h) (add 33 (c480 h st hn) (add 20 (c482 h st hn) (add 17 (c53 h) (add 18 (c82 h st) (add 19 (c190 h) (add 0 (c172 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c484 : Cut (flags t) 10240 8623489024 := propagate (add 3 (c469 h st hn) (add 5 (c113 h st) (add 27 (c478 h st hn) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 12 (c483 h st hn) (add 26 (c382 h st) (add 19 (c455 h st) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 18 (c86 h st) (add 17 (c83 h st) (add 0 (c151 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c485 : Cut (flags t) 139264 8623489024 := propagate (add 12 (c483 h st hn) (add 11 (c484 h st hn) (add 34 (c159 h) (add 3 (c469 h st hn) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 27 (c478 h st hn) (add 10 (c52 h) (add 18 (c78 h st) (add 0 (c44 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c486 : Cut (flags t) 8192 8623489024 := propagate (add 4 (c429 h st hn) (add 6 (c370 h st) (add 3 (c469 h st hn) (add 5 (c113 h st) (add 12 (c483 h st hn) (add 19 (c455 h st) (add 27 (c478 h st hn) (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 11 (c484 h st hn) (add 34 (c159 h) (add 17 (c485 h st hn) (add 20 (c186 h) (add 18 (c6 h) (add 0 (c57 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c487 : Cut (flags t) 8192 33554432 := propagate (add 3 (c469 h st hn) (add 5 (c113 h st) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 2 (c415 h st hn) (add 27 (c478 h st hn) (add 12 (c483 h st hn) (add 19 (c455 h st) (add 33 (c486 h st hn) (add 18 (c215 h) (add 20 (c254 h) (add 17 (c243 h) (add 0 (c186 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c488 : Cut (flags t) 0 33554432 := propagate (add 2 (c415 h st hn) (add 1 (c80 h st) (add 9 (c150 h) (add 4 (c429 h st hn) (add 6 (c370 h st) (add 3 (c469 h st hn) (add 5 (c113 h st) (add 13 (c487 h st hn) (add 12 (c69 h st) (add 11 (c117 h st) (add 0 (c3 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c489 : Cut (flags t) 8 0 := propagate (add 25 (c488 h st hn) (add 4 (c76 h st) (add 0 (c46 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c490 : Cut (flags t) 2 0 := propagate (add 3 (c489 h st hn) (add 0 (c90 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c491 : Cut (flags t) 0 16 := propagate (add 3 (c489 h st hn) (add 25 (c488 h st hn) (add 0 (c214 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c492 : Cut (flags t) 0 64 := propagate (add 4 (c491 h st hn) (add 0 (c370 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c493 : Cut (flags t) 8589934624 10240 := propagate (add 6 (c492 h st hn) (add 1 (c490 h st hn) (add 4 (c491 h st hn) (add 12 (c69 h st) (add 0 (c219 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c494 : Cut (flags t) 0 14368 := propagate (add 1 (c490 h st hn) (add 3 (c489 h st hn) (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 10 (c4 h) (add 0 (c116 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c495 : Cut (flags t) 1024 67239968 := propagate (add 1 (c490 h st hn) (add 41 (c362 h st hn) (add 6 (c492 h st hn) (add 2 (c81 h st) (add 0 (c131 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c496 : Cut (flags t) 8589934592 141312 := propagate (add 3 (c489 h st hn) (add 25 (c488 h st hn) (add 26 (c49 h) (add 5 (c493 h st hn) (add 10 (c495 h st hn) (add 27 (c14 h) (add 0 (c312 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c497 : Cut (flags t) 8589934592 139264 := propagate (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 3 (c489 h st hn) (add 25 (c488 h st hn) (add 1 (c490 h st hn) (add 11 (c496 h st hn) (add 18 (c22 h) (add 12 (c256 h) (add 2 (c82 h st) (add 19 (c213 h) (add 5 (c119 h st) (add 0 (c209 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c498 : Cut (flags t) 8589934624 8192 := propagate (add 1 (c490 h st hn) (add 25 (c488 h st hn) (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 17 (c497 h st hn) (add 10 (c17 h) (add 34 (c23 h) (add 12 (c69 h st) (add 11 (c493 h st hn) (add 9 (c2 h) (add 27 (c180 h) (add 2 (c324 h st) (add 0 (c255 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c499 : Cut (flags t) 8589936640 8192 := propagate (add 25 (c488 h st hn) (add 3 (c489 h st hn) (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 5 (c498 h st hn) (add 12 (c256 h) (add 0 (c119 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c500 : Cut (flags t) 8589934592 8192 := propagate (add 6 (c492 h st hn) (add 41 (c362 h st hn) (add 1 (c490 h st hn) (add 25 (c488 h st hn) (add 17 (c497 h st hn) (add 10 (c17 h) (add 5 (c498 h st hn) (add 11 (c499 h st hn) (add 9 (c1 h) (add 2 (c324 h st) (add 0 (c130 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c501 : Cut (flags t) 512 32 := propagate (add 1 (c490 h st hn) (add 41 (c362 h st hn) (add 6 (c492 h st hn) (add 2 (c324 h st) (add 0 (c130 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c502 : Cut (flags t) 0 10272 := propagate (add 1 (c490 h st hn) (add 3 (c489 h st hn) (add 25 (c488 h st hn) (add 41 (c362 h st hn) (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 9 (c501 h st hn) (add 12 (c494 h st hn) (add 10 (c1 h) (add 2 (c338 h st) (add 17 (c17 h) (add 26 (c131 h st) (add 19 (c287 h) (add 18 (c175 h) (add 20 (c334 h st) (add 0 (c128 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c503 : Cut (flags t) 17247115268 8725472800 := propagate (add 6 (c492 h st hn) (add 4 (c491 h st hn) (add 25 (c488 h st hn) (add 41 (c362 h st hn) (add 3 (c489 h st hn) (add 1 (c490 h st hn) (add 19 (c283 hn) (add 0 (c289 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c504 : Cut (flags t) 4 8224 := propagate (add 3 (c489 h st hn) (add 1 (c490 h st hn) (add 41 (c362 h st hn) (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 25 (c488 h st hn) (add 11 (c502 h st hn) (add 12 (c119 h st) (add 18 (c22 h) (add 10 (c47 h) (add 9 (c501 h st hn) (add 33 (c500 h st hn) (add 26 (c132 h st) (add 27 (c18 h) (add 34 (c180 h) (add 20 (c281 h) (add 17 (c288 h) (add 0 (c503 h st hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c505 : Cut (flags t) 0 8224 := propagate (add 6 (c492 h st hn) (add 41 (c362 h st hn) (add 25 (c488 h st hn) (add 4 (c491 h st hn) (add 1 (c490 h st hn) (add 3 (c489 h st hn) (add 11 (c502 h st hn) (add 10 (c47 h) (add 18 (c22 h) (add 12 (c119 h st) (add 2 (c504 h st hn) (add 19 (c153 h) (add 17 (c82 h st) (add 20 (c141 h st) (add 0 (c144 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c506 : Cut (flags t) 2048 8192 := propagate (add 25 (c488 h st hn) (add 1 (c490 h st hn) (add 3 (c489 h st hn) (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 5 (c505 h st hn) (add 12 (c69 h st) (add 33 (c500 h st hn) (add 10 (c47 h) (add 26 (c194 h) (add 9 (c2 h) (add 27 (c18 h) (add 2 (c324 h st) (add 34 (c180 h) (add 17 (c94 h st) (add 20 (c281 h) (add 19 (c39 h) (add 0 (c74 h st) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c507 : Cut (flags t) 67108896 135278592 := propagate (add 6 (c492 h st hn) (add 19 (c74 h st) (add 0 (c71 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c508 : Cut (flags t) 0 8192 := propagate (add 1 (c490 h st hn) (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 25 (c488 h st hn) (add 33 (c500 h st hn) (add 5 (c505 h st hn) (add 12 (c69 h st) (add 11 (c506 h st hn) (add 9 (c3 h) (add 10 (c4 h) (add 2 (c324 h st) (add 17 (c37 h) (add 26 (c157 h) (add 27 (c18 h) (add 20 (c507 h st hn) (add 18 (c308 h) (add 19 (c73 h st) (add 0 (c175 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c509 : Cut (flags t) 1049600 0 := propagate (add 3 (c489 h st hn) (add 25 (c488 h st hn) (add 6 (c492 h st hn) (add 13 (c508 h st hn) (add 4 (c491 h st hn) (add 11 (c47 h) (add 2 (c338 h st) (add 18 (c308 h) (add 0 (c411 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c510 : Cut (flags t) 67634212 25905469440 := propagate (add 6 (c492 h st hn) (add 4 (c491 h st hn) (add 13 (c508 h st hn) (add 3 (c489 h st hn) (add 1 (c490 h st hn) (add 25 (c488 h st hn) (add 41 (c362 h st hn) (add 9 (c176 hn) (add 0 (c137 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c511 : Cut (flags t) 1056 266240 := propagate (add 3 (c489 h st hn) (add 4 (c491 h st hn) (add 1 (c490 h st hn) (add 25 (c488 h st hn) (add 11 (c47 h) (add 33 (c219 h) (add 26 (c157 h) (add 27 (c18 h) (add 20 (c509 h st hn) (add 17 (c17 h) (add 2 (c338 h st) (add 19 (c175 h) (add 34 (c288 h) (add 0 (c510 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c512 : Cut (flags t) 1056 4096 := propagate (add 3 (c489 h st hn) (add 1 (c490 h st hn) (add 13 (c508 h st hn) (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 25 (c488 h st hn) (add 20 (c509 h st hn) (add 11 (c47 h) (add 2 (c338 h st) (add 33 (c219 h) (add 26 (c157 h) (add 27 (c18 h) (add 18 (c511 h st hn) (add 34 (c286 h) (add 0 (c156 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c513 : Cut (flags t) 1056 0 := propagate (add 3 (c489 h st hn) (add 13 (c508 h st hn) (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 25 (c488 h st hn) (add 2 (c338 h st) (add 17 (c17 h) (add 20 (c509 h st hn) (add 12 (c512 h st hn) (add 19 (c455 h st) (add 9 (c5 h) (add 18 (c10 h) (add 27 (c261 h) (add 34 (c275 h) (add 0 (c156 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c514 : Cut (flags t) 262180 0 := propagate (add 25 (c488 h st hn) (add 41 (c362 h st hn) (add 1 (c490 h st hn) (add 3 (c489 h st hn) (add 13 (c508 h st hn) (add 4 (c491 h st hn) (add 10 (c513 h st hn) (add 11 (c22 h) (add 17 (c48 h) (add 9 (c260 h) (add 27 (c160 h) (add 12 (c5 h) (add 26 (c18 h) (add 33 (c219 h) (add 19 (c29 h) (add 0 (c109 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c515 : Cut (flags t) 134873124 4096 := propagate (add 13 (c508 h st hn) (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 25 (c488 h st hn) (add 1 (c490 h st hn) (add 26 (c18 h) (add 10 (c513 h st hn) (add 33 (c209 h) (add 9 (c193 h) (add 11 (c194 h) (add 0 (c0 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c516 : Cut (flags t) 134217764 1052672 := propagate (add 25 (c488 h st hn) (add 6 (c492 h st hn) (add 13 (c508 h st hn) (add 1 (c490 h st hn) (add 4 (c491 h st hn) (add 18 (c514 h st hn) (add 17 (c192 h) (add 26 (c18 h) (add 19 (c515 h st hn) (add 33 (c313 h) (add 11 (c257 h) (add 0 (c219 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c517 : Cut (flags t) 131108 1576960 := propagate (add 1 (c490 h st hn) (add 41 (c362 h st hn) (add 25 (c488 h st hn) (add 13 (c508 h st hn) (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 27 (c516 h st hn) (add 18 (c514 h st hn) (add 10 (c513 h st hn) (add 34 (c158 h) (add 11 (c56 h) (add 33 (c300 h) (add 9 (c0 h) (add 26 (c29 h) (add 0 (c284 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c518 : Cut (flags t) 36 1576960 := propagate (add 3 (c489 h st hn) (add 25 (c488 h st hn) (add 27 (c516 h st hn) (add 18 (c514 h st hn) (add 10 (c513 h st hn) (add 17 (c517 h st hn) (add 26 (c14 h) (add 0 (c175 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c519 : Cut (flags t) 36 1183744 := propagate (add 1 (c490 h st hn) (add 3 (c489 h st hn) (add 25 (c488 h st hn) (add 41 (c362 h st hn) (add 4 (c491 h st hn) (add 13 (c508 h st hn) (add 6 (c492 h st hn) (add 19 (c518 h st hn) (add 33 (c209 h) (add 27 (c516 h st hn) (add 18 (c514 h st hn) (add 10 (c513 h st hn) (add 9 (c160 h) (add 34 (c288 h) (add 26 (c14 h) (add 11 (c0 h) (add 0 (c178 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c520 : Cut (flags t) 36 1052672 := propagate (add 13 (c508 h st hn) (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 25 (c488 h st hn) (add 1 (c490 h st hn) (add 10 (c513 h st hn) (add 27 (c516 h st hn) (add 19 (c518 h st hn) (add 33 (c209 h) (add 17 (c519 h st hn) (add 26 (c39 h) (add 34 (c158 h) (add 9 (c276 h) (add 11 (c194 h) (add 0 (c0 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c521 : Cut (flags t) 4128 135266304 := propagate (add 13 (c508 h st hn) (add 6 (c492 h st hn) (add 19 (c455 h st) (add 10 (c513 h st hn) (add 26 (c147 h) (add 0 (c72 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c522 : Cut (flags t) 36 1048576 := propagate (add 4 (c491 h st hn) (add 25 (c488 h st hn) (add 6 (c492 h st hn) (add 13 (c508 h st hn) (add 18 (c514 h st hn) (add 12 (c520 h st hn) (add 19 (c455 h st) (add 9 (c5 h) (add 17 (c10 h) (add 27 (c521 h st hn) (add 34 (c50 h) (add 33 (c259 h) (add 11 (c191 h) (add 0 (c159 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c523 : Cut (flags t) 0 1573380 := propagate (add 25 (c488 h st hn) (add 17 (c8 h) (add 18 (c9 h) (add 0 (c48 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c524 : Cut (flags t) 32 1048576 := propagate (add 1 (c490 h st hn) (add 25 (c488 h st hn) (add 4 (c491 h st hn) (add 13 (c508 h st hn) (add 6 (c492 h st hn) (add 10 (c513 h st hn) (add 2 (c522 h st hn) (add 9 (c150 h) (add 19 (c523 h st hn) (add 12 (c455 h st) (add 11 (c0 h) (add 34 (c56 h) (add 18 (c22 h) (add 17 (c7 h) (add 26 (c165 h) (add 27 (c158 h) (add 33 (c194 h) (add 0 (c262 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c525 : Cut (flags t) 524320 4 := propagate (add 1 (c490 h st hn) (add 25 (c488 h st hn) (add 4 (c491 h st hn) (add 13 (c508 h st hn) (add 6 (c492 h st hn) (add 20 (c524 h st hn) (add 9 (c38 h) (add 10 (c513 h st hn) (add 12 (c455 h st) (add 11 (c0 h) (add 34 (c56 h) (add 18 (c22 h) (add 17 (c82 h st) (add 33 (c152 h) (add 0 (c218 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c526 : Cut (flags t) 68290592 8724944388 := propagate (add 13 (c508 h st hn) (add 6 (c492 h st hn) (add 4 (c491 h st hn) (add 41 (c362 h st hn) (add 25 (c488 h st hn) (add 1 (c490 h st hn) (add 3 (c489 h st hn) (add 34 (c181 hn) (add 0 (c56 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c527 : Cut (flags t) 131104 4100 := propagate (add 13 (c508 h st hn) (add 4 (c491 h st hn) (add 25 (c488 h st hn) (add 1 (c490 h st hn) (add 19 (c525 h st hn) (add 18 (c48 h) (add 33 (c215 h) (add 26 (c313 h) (add 20 (c524 h st hn) (add 27 (c189 h) (add 9 (c38 h) (add 10 (c513 h st hn) (add 11 (c0 h) (add 0 (c526 h st hn) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c528 : Cut (flags t) 131104 4 := propagate (add 4 (c491 h st hn) (add 25 (c488 h st hn) (add 6 (c492 h st hn) (add 13 (c508 h st hn) (add 19 (c525 h st hn) (add 20 (c524 h st hn) (add 18 (c48 h) (add 33 (c215 h) (add 26 (c313 h) (add 12 (c527 h st hn) (add 11 (c184 h) (add 34 (c290 h) (add 0 (c230 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c529 : Cut (flags t) 32 4 := propagate (add 1 (c490 h st hn) (add 4 (c491 h st hn) (add 25 (c488 h st hn) (add 13 (c508 h st hn) (add 6 (c492 h st hn) (add 20 (c524 h st hn) (add 9 (c38 h) (add 10 (c513 h st hn) (add 19 (c525 h st hn) (add 17 (c528 h st hn) (add 18 (c6 h) (add 27 (c170 h) (add 11 (c22 h) (add 34 (c57 h) (add 12 (c0 h) (add 33 (c159 h) (add 0 (c264 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c530 : Cut (flags t) 32 655360 := propagate (add 4 (c491 h st hn) (add 13 (c508 h st hn) (add 25 (c488 h st hn) (add 6 (c492 h st hn) (add 41 (c362 h st hn) (add 2 (c529 h st hn) (add 20 (c524 h st hn) (add 18 (c514 h st hn) (add 11 (c411 h st) (add 10 (c513 h st hn) (add 27 (c170 h) (add 26 (c175 h) (add 33 (c213 h) (add 12 (c195 h) (add 0 (c29 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c531 : Cut (flags t) 32 524288 := propagate (add 4 (c491 h st hn) (add 13 (c508 h st hn) (add 6 (c492 h st hn) (add 25 (c488 h st hn) (add 2 (c529 h st hn) (add 20 (c524 h st hn) (add 18 (c514 h st hn) (add 11 (c411 h st) (add 17 (c530 h st hn) (add 33 (c216 h) (add 26 (c182 h) (add 0 (c313 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c532 : Cut (flags t) 32 0 := propagate (add 6 (c492 h st hn) (add 4 (c491 h st hn) (add 20 (c524 h st hn) (add 2 (c529 h st hn) (add 18 (c514 h st hn) (add 34 (c281 h) (add 19 (c531 h st hn) (add 33 (c209 h) (add 0 (c152 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c533 : Cut (flags t) 512 0 := propagate (add 5 (c532 h st hn) (add 0 (c501 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c534 : Cut (flags t) 1572868 0 := propagate (add 25 (c488 h st hn) (add 4 (c491 h st hn) (add 1 (c490 h st hn) (add 41 (c362 h st hn) (add 5 (c532 h st hn) (add 6 (c492 h st hn) (add 13 (c508 h st hn) (add 10 (c509 h st hn) (add 34 (c281 h) (add 18 (c308 h) (add 11 (c230 h) (add 33 (c152 h) (add 26 (c49 h) (add 27 (c265 h) (add 17 (c135 h st) (add 0 (c170 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c535 : Cut (flags t) 67635204 25905464320 := propagate (add 9 (c533 h st hn) (add 6 (c492 h st hn) (add 13 (c508 h st hn) (add 4 (c491 h st hn) (add 41 (c362 h st hn) (add 25 (c488 h st hn) (add 5 (c532 h st hn) (add 3 (c489 h st hn) (add 1 (c490 h st hn) (add 12 (c177 hn) (add 0 (c179 hn) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c536 : Cut (flags t) 526340 131072 := propagate (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 13 (c508 h st hn) (add 3 (c489 h st hn) (add 25 (c488 h st hn) (add 20 (c534 h st hn) (add 10 (c47 h) (add 34 (c56 h) (add 18 (c22 h) (add 27 (c192 h) (add 26 (c14 h) (add 33 (c49 h) (add 0 (c535 h st hn) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c537 : Cut (flags t) 0 6144 := propagate (add 3 (c489 h st hn) (add 5 (c532 h st hn) (add 4 (c491 h st hn) (add 6 (c492 h st hn) (add 1 (c490 h st hn) (add 9 (c533 h st hn) (add 10 (c116 h st) (add 0 (c0 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c538 : Cut (flags t) 5124 0 := propagate (add 1 (c490 h st hn) (add 5 (c532 h st hn) (add 41 (c362 h st hn) (add 6 (c492 h st hn) (add 13 (c508 h st hn) (add 26 (c131 h st) (add 0 (c223 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c539 : Cut (flags t) 524292 131072 := propagate (add 1 (c490 h st hn) (add 4 (c491 h st hn) (add 9 (c533 h st hn) (add 25 (c488 h st hn) (add 3 (c489 h st hn) (add 20 (c534 h st hn) (add 11 (c536 h st hn) (add 12 (c537 h st hn) (add 10 (c538 h st hn) (add 18 (c260 h) (add 33 (c294 h) (add 27 (c192 h) (add 26 (c49 h) (add 0 (c14 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c540 : Cut (flags t) 524292 2048 := propagate (add 4 (c491 h st hn) (add 13 (c508 h st hn) (add 6 (c492 h st hn) (add 25 (c488 h st hn) (add 17 (c539 h st hn) (add 18 (c48 h) (add 20 (c534 h st hn) (add 12 (c537 h st hn) (add 33 (c294 h) (add 34 (c23 h) (add 27 (c263 h) (add 0 (c158 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c541 : Cut (flags t) 524292 0 := propagate (add 25 (c488 h st hn) (add 6 (c492 h st hn) (add 41 (c362 h st hn) (add 5 (c532 h st hn) (add 1 (c490 h st hn) (add 13 (c508 h st hn) (add 4 (c491 h st hn) (add 3 (c489 h st hn) (add 20 (c534 h st hn) (add 17 (c539 h st hn) (add 18 (c48 h) (add 10 (c17 h) (add 11 (c540 h st hn) (add 12 (c127 h st) (add 34 (c56 h) (add 33 (c256 h) (add 27 (c158 h) (add 26 (c132 h st) (add 0 (c18 h) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c542 : Cut (flags t) 2052 0 := propagate (add 1 (c490 h st hn) (add 5 (c532 h st hn) (add 41 (c362 h st hn) (add 4 (c491 h st hn) (add 25 (c488 h st hn) (add 13 (c508 h st hn) (add 6 (c492 h st hn) (add 19 (c541 h st hn) (add 34 (c56 h) (add 18 (c22 h) (add 26 (c134 h st) (add 27 (c18 h) (add 33 (c49 h) (add 17 (c175 h) (add 12 (c26 h) (add 20 (c158 h) (add 0 (c183 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c543 : Cut (flags t) 4 8589934592 := propagate (add 1 (c490 h st hn) (add 3 (c489 h st hn) (add 5 (c532 h st hn) (add 25 (c488 h st hn) (add 41 (c362 h st hn) (add 4 (c491 h st hn) (add 13 (c508 h st hn) (add 6 (c492 h st hn) (add 9 (c533 h st hn) (add 11 (c542 h st hn) (add 12 (c537 h st hn) (add 10 (c538 h st hn) (add 18 (c260 h) (add 19 (c541 h st hn) (add 20 (c411 h st) (add 17 (c10 h) (add 26 (c313 h) (add 34 (c159 h) (add 27 (c18 h) (add 0 (c285 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c544 : Cut (flags t) 8590069764 17248816128 := propagate (add 25 (c488 h st hn) (add 6 (c492 h st hn) (add 13 (c508 h st hn) (add 4 (c491 h st hn) (add 41 (c362 h st hn) (add 9 (c533 h st hn) (add 5 (c532 h st hn) (add 3 (c489 h st hn) (add 1 (c490 h st hn) (add 27 (c258 hn) (add 0 (c158 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c545 : Cut (flags t) 4 0 := propagate (add 1 (c490 h st hn) (add 13 (c508 h st hn) (add 4 (c491 h st hn) (add 9 (c533 h st hn) (add 25 (c488 h st hn) (add 19 (c541 h st hn) (add 11 (c542 h st hn) (add 12 (c537 h st hn) (add 10 (c538 h st hn) (add 18 (c260 h) (add 20 (c411 h st) (add 17 (c10 h) (add 33 (c543 h st hn) (add 34 (c23 h) (add 26 (c49 h) (add 0 (c544 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c546 : Cut (flags t) 1024 0 := propagate (add 2 (c545 h st hn) (add 3 (c489 h st hn) (add 0 (c338 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c547 : Cut (flags t) 0 264192 := propagate (add 5 (c532 h st hn) (add 9 (c533 h st hn) (add 1 (c490 h st hn) (add 2 (c545 h st hn) (add 4 (c491 h st hn) (add 25 (c488 h st hn) (add 6 (c492 h st hn) (add 13 (c508 h st hn) (add 10 (c546 h st hn) (add 12 (c537 h st hn) (add 19 (c153 h) (add 20 (c523 h st hn) (add 34 (c230 h) (add 17 (c84 h st) (add 27 (c58 h) (add 26 (c290 h) (add 0 (c147 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c548 : Cut (flags t) 0 2048 := propagate (add 1 (c490 h st hn) (add 5 (c532 h st hn) (add 9 (c533 h st hn) (add 2 (c545 h st hn) (add 10 (c546 h st hn) (add 4 (c491 h st hn) (add 25 (c488 h st hn) (add 13 (c508 h st hn) (add 6 (c492 h st hn) (add 12 (c537 h st hn) (add 19 (c153 h) (add 20 (c523 h st hn) (add 18 (c547 h st hn) (add 17 (c48 h) (add 34 (c57 h) (add 27 (c170 h) (add 33 (c159 h) (add 0 (c264 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c549 : Cut (flags t) 17179869184 0 := propagate (add 11 (c548 h st hn) (add 13 (c508 h st hn) (add 6 (c492 h st hn) (add 4 (c491 h st hn) (add 0 (c56 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c550 : Cut (flags t) 262144 0 := propagate (add 11 (c548 h st hn) (add 25 (c488 h st hn) (add 0 (c22 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c551 : Cut (flags t) 0 131072 := propagate (add 11 (c548 h st hn) (add 1 (c490 h st hn) (add 2 (c545 h st hn) (add 18 (c550 h st hn) (add 0 (c82 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c552 : Cut (flags t) 4096 0 := propagate (add 1 (c490 h st hn) (add 3 (c489 h st hn) (add 5 (c532 h st hn) (add 13 (c508 h st hn) (add 18 (c550 h st hn) (add 11 (c548 h st hn) (add 4 (c491 h st hn) (add 2 (c545 h st hn) (add 6 (c492 h st hn) (add 19 (c153 h) (add 0 (c143 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c553 : Cut (flags t) 0 524288 := propagate (add 12 (c552 h st hn) (add 6 (c492 h st hn) (add 4 (c491 h st hn) (add 17 (c551 h st hn) (add 5 (c532 h st hn) (add 13 (c508 h st hn) (add 11 (c548 h st hn) (add 10 (c546 h st hn) (add 3 (c489 h st hn) (add 0 (c122 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c554 : Cut (flags t) 67108864 0 := propagate (add 12 (c552 h st hn) (add 19 (c553 h st hn) (add 10 (c546 h st hn) (add 9 (c533 h st hn) (add 17 (c551 h st hn) (add 0 (c165 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c555 : Cut (flags t) 0 1048576 := propagate (add 19 (c553 h st hn) (add 6 (c492 h st hn) (add 41 (c362 h st hn) (add 25 (c488 h st hn) (add 13 (c508 h st hn) (add 4 (c491 h st hn) (add 17 (c551 h st hn) (add 12 (c552 h st hn) (add 18 (c550 h st hn) (add 11 (c548 h st hn) (add 10 (c546 h st hn) (add 5 (c532 h st hn) (add 3 (c489 h st hn) (add 0 (c127 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c556 : Cut (flags t) 0 8589934592 := propagate (add 26 (c554 h st hn) (add 41 (c362 h st hn) (add 5 (c532 h st hn) (add 12 (c552 h st hn) (add 0 (c27 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c557 : Cut (flags t) 134217728 0 := propagate (add 20 (c555 h st hn) (add 13 (c508 h st hn) (add 17 (c551 h st hn) (add 0 (c189 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c558 : Cut (flags t) 0 0 := propagate (add 33 (c556 h st hn) (add 27 (c557 h st hn) (add 6 (c492 h st hn) (add 13 (c508 h st hn) (add 11 (c548 h st hn) (add 4 (c491 h st hn) (add 17 (c551 h st hn) (add 25 (c488 h st hn) (add 20 (c555 h st hn) (add 41 (c362 h st hn) (add 19 (c553 h st hn) (add 34 (c549 h st hn) (add 26 (c554 h st hn) (add 18 (c550 h st hn) (add 12 (c552 h st hn) (add 1 (c490 h st hn) (add 10 (c546 h st hn) (add 9 (c533 h st hn) (add 5 (c532 h st hn) (add 3 (c489 h st hn) (add 2 (c545 h st hn) (add 0 (c217 hn) (nil (flags t)))))))))))))))))))))))) (by decide +kernel)
include h st in
theorem cover : Canon 5 t := by
  by_contra hn
  exact c558 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K5
