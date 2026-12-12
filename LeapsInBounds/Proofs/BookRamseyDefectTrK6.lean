module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K6
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 6 t) (st : Stable 6 t) (hn : ¬ Canon 6 t)
include h in
private theorem c0 : Cut (flags t) 94 0 := h.colCut 0 0 (by decide +kernel)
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
private theorem c6 : Cut (flags t) 0 15872 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c7 : Cut (flags t) 11264 0 := h.colCut 1 0 (by decide +kernel)
include h in
private theorem c8 : Cut (flags t) 0 918020 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c9 : Cut (flags t) 0 1442308 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c10 : Cut (flags t) 0 1704452 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c11 : Cut (flags t) 0 1835524 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c12 : Cut (flags t) 0 1966592 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c13 : Cut (flags t) 1441792 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 0 100795400 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 0 234882056 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 0 235012104 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 33686528 0 := h.colCut 3 0 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 134349824 0 := h.colCut 3 0 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 167773184 0 := h.colCut 3 0 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 0 25803622400 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 17180133376 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 17213425664 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 17213685760 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 0 8657571872 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 2199023783936 0 := h.colCut 5 1 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 0 135274560 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 0 17180926016 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 0 2199024312384 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 0 17314095168 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c30 : Cut (flags t) 0 2199157481536 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c31 : Cut (flags t) 0 2216203132992 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c32 : Cut (flags t) 0 17315135552 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 0 2199158521920 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c34 : Cut (flags t) 0 2216204173376 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c35 : Cut (flags t) 0 17315143680 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c36 : Cut (flags t) 0 2199158530048 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c37 : Cut (flags t) 0 2216204181504 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c38 : Cut (flags t) 0 2216337350656 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c39 : Cut (flags t) 0 2216338391040 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c40 : Cut (flags t) 17314095104 0 := h.colCut 6 0 (by decide +kernel)
include h in
private theorem c41 : Cut (flags t) 17315135488 0 := h.colCut 6 0 (by decide +kernel)
include h in
private theorem c42 : Cut (flags t) 2216337342464 0 := h.colCut 6 2 (by decide +kernel)
include h in
private theorem c43 : Cut (flags t) 518 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c44 : Cut (flags t) 8258 0 := h.pairCut 1 6 (by decide +kernel)
include h in
private theorem c45 : Cut (flags t) 134226944 0 := h.pairCut 1 6 (by decide +kernel)
include h in
private theorem c46 : Cut (flags t) 17179879424 0 := h.pairCut 1 6 (by decide +kernel)
include h in
private theorem c47 : Cut (flags t) 2199023267840 0 := h.pairCut 1 6 (by decide +kernel)
include h in
private theorem c48 : Cut (flags t) 1048644 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c49 : Cut (flags t) 135397376 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c50 : Cut (flags t) 2199024828416 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c51 : Cut (flags t) 33554456 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c52 : Cut (flags t) 17347641344 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c53 : Cut (flags t) 2216303788104 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c54 : Cut (flags t) 2216304967680 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c55 : Cut (flags t) 134217800 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c56 : Cut (flags t) 2199224582144 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c57 : Cut (flags t) 2207613200464 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c58 : Cut (flags t) 17179869264 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c59 : Cut (flags t) 2224793059328 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c60 : Cut (flags t) 2199023255648 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c61 : Cut (flags t) 8 16 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c62 : Cut (flags t) 1048 2048 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c63 : Cut (flags t) 1024 2072 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c64 : Cut (flags t) 131096 265216 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c65 : Cut (flags t) 131072 265240 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c66 : Cut (flags t) 67108864 8590330904 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c67 : Cut (flags t) 134220824 25770196992 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c68 : Cut (flags t) 2 4 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c69 : Cut (flags t) 1024 131078 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c70 : Cut (flags t) 1030 131072 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c71 : Cut (flags t) 2048 393222 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c72 : Cut (flags t) 3072 262150 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c73 : Cut (flags t) 6144 655366 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c74 : Cut (flags t) 6144 786462 := symCut h.toModel st (![0,2,1,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c75 : Cut (flags t) 67770368 8591254558 := symCut h.toModel st (![0,2,1,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c76 : Cut (flags t) 2 8 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c77 : Cut (flags t) 4 24 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c78 : Cut (flags t) 532 33554442 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c79 : Cut (flags t) 512 33554462 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c80 : Cut (flags t) 2068 33685514 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c81 : Cut (flags t) 2048 33685534 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c82 : Cut (flags t) 2078 33685504 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c83 : Cut (flags t) 6164 100663306 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c84 : Cut (flags t) 6144 100663326 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c85 : Cut (flags t) 4116 100794378 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c86 : Cut (flags t) 661504 8757706782 := symCut h.toModel st (![0,3,4,1,2,5,6]) (![0,2,1]) (by decide +kernel)
include h in
private theorem c87 : Cut (flags t) 1056768 0 := h.momentCut {1,2,6} {0,1} (1) (by decide +kernel)
include h in
private theorem c88 : Cut (flags t) 134610944 0 := h.momentCut {2,3,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c89 : Cut (flags t) 134227968 0 := h.momentCut {1,3,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c90 : Cut (flags t) 167772160 0 := h.momentCut {3,4,6} {0,2} (1) (by decide +kernel)
include h in
private theorem c91 : Cut (flags t) 8704 0 := h.momentCut {1,2,6} {0,1} (1) (by decide +kernel)
include h in
private theorem c92 : Cut (flags t) 201338880 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c93 : Cut (flags t) 203167824 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c94 : Cut (flags t) 134356992 0 := h.momentCut {1,2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c95 : Cut (flags t) 25836912640 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c96 : Cut (flags t) 2199023788032 0 := h.momentCut {1,2,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c97 : Cut (flags t) 2199090505812 25939416618 := reject hn (by decide +kernel)
include h in
private theorem c98 : Cut (flags t) 92 0 := h.momentCut {2,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c99 : Cut (flags t) 2199090373632 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c100 : Cut (flags t) 272384 0 := h.momentCut {1,2,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c101 : Cut (flags t) 2199024308224 0 := h.momentCut {1,2,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c102 : Cut (flags t) 2199124060244 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c103 : Cut (flags t) 512 6 := h.momentCut {1,2} {0,1} (1) (by decide +kernel)
include h in
private theorem c104 : Cut (flags t) 62 0 := h.momentCut {0,1,2,3,4,5,6} ∅ (2) (by decide +kernel)
include h in
private theorem c105 : Cut (flags t) 1049088 0 := h.momentCut {1,2,6} {0,1} (1) (by decide +kernel)
include h in
private theorem c106 : Cut (flags t) 2199158787132 0 := h.totalCut (by decide +kernel)
include h in
private theorem c107 : Cut (flags t) 140288 0 := h.momentCut {1,2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c108 : Cut (flags t) 2207647016020 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c109 : Cut (flags t) 2207747407872 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c110 : Cut (flags t) 17179872256 0 := h.momentCut {1,3,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c111 : Cut (flags t) 17180139520 0 := h.momentCut {1,2,4,6} {0} (1) (by decide +kernel)
include h in
private theorem c112 : Cut (flags t) 2216271415326 0 := h.totalCut (by decide +kernel)
include h st in
private theorem c113 : Cut (flags t) 2216304836608 0 := propagate (add 18 (c23 h) (add 11 (c22 h) (add 17 (c54 h) (add 13 (c87 h) (add 9 (c105 h) (add 12 (c101 h) (add 19 (c50 h) (add 1 (c4 h) (add 10 (c6 h) (add 2 (c8 h) (add 0 (c70 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c114 : Cut (flags t) 2216303919168 0 := propagate (add 10 (c17 h) (add 18 (c23 h) (add 11 (c22 h) (add 4 (c58 h) (add 3 (c53 h) (add 0 (c65 h st) (nil (flags t)))))))) (by decide +kernel)
include h st in
private theorem c115 : Cut (flags t) 33554440 0 := propagate (add 4 (c61 h st) (add 0 (c51 h) (nil (flags t)))) (by decide +kernel)
include h in
private theorem c116 : Cut (flags t) 2199090372608 2050 := propagate (add 12 (c47 h) (add 9 (c91 h) (add 10 (c99 h) (add 0 (c1 h) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c117 : Cut (flags t) 2216303788032 0 := propagate (add 33 (c59 h) (add 27 (c42 h) (add 11 (c22 h) (add 18 (c23 h) (add 20 (c113 h st) (add 3 (c115 h st) (add 1 (c76 h st) (add 13 (c116 h) (add 6 (c26 h) (add 4 (c58 h) (add 17 (c114 h st) (add 10 (c63 h st) (add 0 (c66 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c118 : Cut (flags t) 0 10776 := propagate (add 1 (c76 h st) (add 10 (c63 h st) (add 0 (c2 h) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c119 : Cut (flags t) 17246978048 8758763528 := propagate (add 1 (c76 h st) (add 6 (c26 h) (add 4 (c58 h) (add 2 (c77 h st) (add 9 (c79 h st) (add 11 (c118 h st) (add 18 (c21 h) (add 10 (c110 h) (add 17 (c71 h st) (add 19 (c11 h) (add 12 (c3 h) (add 0 (c75 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h in
private theorem c120 : Cut (flags t) 2216270241792 2 := propagate (add 11 (c46 h) (add 0 (c116 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c121 : Cut (flags t) 2216270233600 8 := propagate (add 25 (c117 h st) (add 33 (c59 h) (add 27 (c42 h) (add 1 (c76 h st) (add 13 (c120 h) (add 20 (c119 h st) (add 9 (c105 h) (add 12 (c101 h) (add 11 (c4 h) (add 10 (c3 h) (add 0 (c110 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c122 : Cut (flags t) 2216270233600 2 := propagate (add 3 (c121 h st) (add 4 (c61 h st) (add 6 (c58 h) (add 27 (c42 h) (add 13 (c120 h) (add 20 (c26 h) (add 9 (c105 h) (add 12 (c101 h) (add 11 (c4 h) (add 10 (c3 h) (add 0 (c110 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c123 : Cut (flags t) 2216271284224 0 := propagate (add 1 (c122 h st) (add 2 (c68 h st) (add 3 (c121 h st) (add 4 (c61 h st) (add 25 (c117 h st) (add 17 (c112 h) (add 0 (c82 h st) (nil (flags t))))))))) (by decide +kernel)
include h st in
private theorem c124 : Cut (flags t) 2216270233600 8192 := propagate (add 1 (c122 h st) (add 2 (c68 h st) (add 9 (c43 h) (add 3 (c121 h st) (add 4 (c61 h st) (add 6 (c58 h) (add 27 (c42 h) (add 20 (c26 h) (add 12 (c101 h) (add 11 (c123 h st) (add 10 (c6 h) (add 0 (c62 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c125 : Cut (flags t) 2216270233600 0 := propagate (add 3 (c121 h st) (add 4 (c61 h st) (add 1 (c122 h st) (add 2 (c68 h st) (add 9 (c43 h) (add 13 (c124 h st) (add 11 (c46 h) (add 20 (c87 h) (add 19 (c96 h) (add 10 (c99 h) (add 18 (c111 h) (add 17 (c12 h) (add 0 (c64 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c126 : Cut (flags t) 2216203132928 0 := propagate (add 11 (c46 h) (add 12 (c47 h) (add 20 (c87 h) (add 9 (c91 h) (add 19 (c96 h) (add 18 (c111 h) (add 17 (c12 h) (add 10 (c107 h) (add 1 (c1 h) (add 3 (c76 h st) (add 4 (c61 h st) (add 0 (c64 h st) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c127 : Cut (flags t) 0 10256 := propagate (add 3 (c61 h st) (add 1 (c76 h st) (add 2 (c77 h st) (add 9 (c118 h st) (add 0 (c103 h) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c128 : Cut (flags t) 2216203124736 2048 := propagate (add 13 (c126 h st) (add 27 (c42 h) (add 4 (c127 h st) (add 6 (c58 h) (add 20 (c26 h) (add 9 (c105 h) (add 12 (c101 h) (add 10 (c6 h) (add 1 (c4 h) (add 3 (c62 h st) (add 0 (c76 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c129 : Cut (flags t) 2216203124736 0 := propagate (add 27 (c42 h) (add 33 (c59 h) (add 26 (c125 h st) (add 13 (c126 h st) (add 11 (c128 h st) (add 25 (c22 h) (add 10 (c110 h) (add 3 (c15 h) (add 4 (c61 h st) (add 6 (c58 h) (add 20 (c26 h) (add 9 (c105 h) (add 12 (c101 h) (add 19 (c50 h) (add 1 (c3 h) (add 5 (c24 h) (add 2 (c68 h st) (add 0 (c104 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c130 : Cut (flags t) 2058 17179877376 := propagate (add 25 (c115 h st) (add 4 (c61 h st) (add 2 (c68 h st) (add 6 (c0 h) (add 17 (c82 h st) (add 27 (c29 h) (add 20 (c27 h) (add 0 (c49 h) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c131 : Cut (flags t) 2199023257608 8768 := propagate (add 34 (c129 h st) (add 1 (c130 h st) (add 4 (c61 h st) (add 27 (c29 h) (add 20 (c27 h) (add 17 (c49 h) (add 26 (c56 h) (add 33 (c109 h) (add 12 (c101 h) (add 19 (c50 h) (add 10 (c3 h) (add 5 (c24 h) (add 2 (c69 h st) (add 18 (c67 h st) (add 0 (c106 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c132 : Cut (flags t) 2199023257608 8704 := propagate (add 34 (c129 h st) (add 1 (c130 h st) (add 4 (c61 h st) (add 6 (c131 h st) (add 27 (c55 h) (add 2 (c98 h) (add 20 (c35 h) (add 12 (c101 h) (add 10 (c3 h) (add 17 (c69 h st) (add 18 (c72 h st) (add 0 (c13 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c133 : Cut (flags t) 2199023257608 8192 := propagate (add 34 (c129 h st) (add 4 (c61 h st) (add 1 (c130 h st) (add 9 (c132 h st) (add 2 (c103 h) (add 20 (c105 h) (add 6 (c98 h) (add 0 (c27 h) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c134 : Cut (flags t) 2199023257616 8256 := propagate (add 3 (c133 h st) (add 1 (c76 h st) (add 34 (c129 h st) (add 27 (c29 h) (add 20 (c27 h) (add 17 (c49 h) (add 26 (c56 h) (add 25 (c90 h) (add 2 (c80 h st) (add 10 (c69 h st) (add 0 (c14 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c135 : Cut (flags t) 2199024306240 8192 := propagate (add 3 (c133 h st) (add 1 (c76 h st) (add 9 (c105 h) (add 12 (c101 h) (add 2 (c48 h) (add 10 (c3 h) (add 17 (c69 h st) (add 18 (c72 h st) (add 0 (c13 h) (nil (flags t))))))))))) (by decide +kernel)
include h st in
private theorem c136 : Cut (flags t) 2199023386624 1056774 := propagate (add 9 (c103 h) (add 34 (c129 h st) (add 27 (c35 h) (add 18 (c88 h) (add 10 (c18 h) (add 19 (c11 h) (add 12 (c3 h) (add 0 (c25 h) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c137 : Cut (flags t) 2199023255552 1056780 := propagate (add 34 (c129 h st) (add 27 (c35 h) (add 25 (c90 h) (add 26 (c56 h) (add 1 (c76 h st) (add 17 (c136 h st) (add 10 (c69 h st) (add 0 (c14 h) (nil (flags t)))))))))) (by decide +kernel)
include h st in
private theorem c138 : Cut (flags t) 2199023257616 8192 := propagate (add 3 (c133 h st) (add 1 (c76 h st) (add 34 (c129 h st) (add 6 (c134 h st) (add 20 (c135 h st) (add 27 (c35 h) (add 26 (c56 h) (add 25 (c90 h) (add 2 (c137 h st) (add 17 (c80 h st) (add 12 (c83 h st) (add 9 (c78 h st) (add 10 (c18 h) (add 0 (c3 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c139 : Cut (flags t) 2199023257600 8192 := propagate (add 34 (c129 h st) (add 3 (c133 h st) (add 1 (c76 h st) (add 4 (c138 h st) (add 2 (c77 h st) (add 9 (c103 h) (add 20 (c137 h st) (add 12 (c101 h) (add 6 (c135 h st) (add 10 (c3 h) (add 27 (c29 h) (add 17 (c69 h st) (add 0 (c18 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c140 : Cut (flags t) 2199024304128 8194 := propagate (add 11 (c139 h st) (add 9 (c105 h) (add 12 (c101 h) (add 0 (c4 h) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c141 : Cut (flags t) 2199023255552 8194 := propagate (add 11 (c139 h st) (add 4 (c127 h st) (add 34 (c129 h st) (add 20 (c140 h st) (add 6 (c27 h) (add 27 (c35 h) (add 3 (c55 h) (add 26 (c56 h) (add 25 (c90 h) (add 33 (c109 h) (add 2 (c137 h st) (add 18 (c20 h) (add 9 (c78 h st) (add 17 (c88 h) (add 12 (c4 h) (add 0 (c85 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c142 : Cut (flags t) 2199023255552 8192 := propagate (add 34 (c129 h st) (add 11 (c139 h st) (add 4 (c127 h st) (add 1 (c141 h st) (add 2 (c68 h st) (add 3 (c76 h st) (add 9 (c43 h) (add 6 (c0 h) (add 10 (c62 h st) (add 20 (c27 h) (add 12 (c6 h) (add 0 (c101 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c143 : Cut (flags t) 2199023255554 0 := propagate (add 13 (c142 h st) (add 19 (c96 h) (add 20 (c87 h) (add 12 (c47 h) (add 34 (c129 h st) (add 2 (c68 h st) (add 3 (c76 h st) (add 6 (c44 h) (add 4 (c61 h st) (add 27 (c32 h) (add 5 (c104 h) (add 26 (c56 h) (add 33 (c109 h) (add 0 (c24 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c144 : Cut (flags t) 1032 2048 := propagate (add 4 (c61 h st) (add 0 (c62 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c145 : Cut (flags t) 2199023255552 2048 := propagate (add 1 (c143 h st) (add 13 (c142 h st) (add 19 (c96 h) (add 9 (c91 h) (add 20 (c87 h) (add 12 (c47 h) (add 34 (c129 h st) (add 26 (c116 h) (add 10 (c1 h) (add 17 (c107 h) (add 27 (c45 h) (add 2 (c10 h) (add 18 (c12 h) (add 6 (c32 h) (add 5 (c60 h) (add 33 (c24 h) (add 3 (c144 h st) (add 4 (c63 h st) (add 25 (c16 h) (add 0 (c108 h) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h hn in
private theorem c146 : Cut (flags t) 2199090505812 25905862186 := propagate (add 25 (c97 hn) (add 0 (c102 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c147 : Cut (flags t) 2199023255552 8 := propagate (add 34 (c129 h st) (add 13 (c142 h st) (add 20 (c87 h) (add 11 (c145 h st) (add 27 (c89 h) (add 6 (c32 h) (add 5 (c60 h) (add 9 (c91 h) (add 19 (c96 h) (add 18 (c100 h) (add 17 (c12 h) (add 2 (c11 h) (add 10 (c7 h) (add 1 (c143 h st) (add 12 (c47 h) (add 4 (c77 h st) (add 33 (c57 h) (add 26 (c24 h) (add 0 (c146 h hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c148 : Cut (flags t) 2199023255552 0 := propagate (add 34 (c129 h st) (add 13 (c142 h st) (add 20 (c87 h) (add 9 (c91 h) (add 19 (c96 h) (add 11 (c145 h st) (add 27 (c89 h) (add 18 (c100 h) (add 6 (c32 h) (add 2 (c11 h) (add 3 (c147 h st hn) (add 4 (c61 h st) (add 0 (c98 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c149 : Cut (flags t) 10240 0 := propagate (add 41 (c148 h st hn) (add 34 (c46 h) (add 20 (c87 h) (add 27 (c89 h) (add 0 (c39 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c150 : Cut (flags t) 8 17179877376 := propagate (add 41 (c148 h st hn) (add 6 (c31 h) (add 27 (c38 h) (add 0 (c55 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c151 : Cut (flags t) 8 8192 := propagate (add 41 (c148 h st hn) (add 4 (c61 h st) (add 34 (c150 h st hn) (add 6 (c58 h) (add 27 (c30 h) (add 20 (c28 h) (add 0 (c41 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c152 : Cut (flags t) 8 4098 := propagate (add 13 (c151 h st hn) (add 11 (c149 h st hn) (add 9 (c91 h) (add 10 (c1 h) (add 0 (c144 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c153 : Cut (flags t) 8192 6146 := propagate (add 41 (c148 h st hn) (add 3 (c152 h st hn) (add 20 (c87 h) (add 9 (c91 h) (add 10 (c1 h) (add 27 (c45 h) (add 4 (c63 h st) (add 34 (c39 h) (add 6 (c33 h) (add 0 (c58 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c154 : Cut (flags t) 0 6146 := propagate (add 41 (c148 h st hn) (add 3 (c152 h st hn) (add 13 (c153 h st hn) (add 9 (c4 h) (add 4 (c127 h st) (add 10 (c5 h) (add 2 (c103 h) (add 20 (c105 h) (add 25 (c78 h st) (add 27 (c36 h) (add 0 (c19 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c155 : Cut (flags t) 3072 2 := propagate (add 41 (c148 h st hn) (add 13 (c149 h st hn) (add 34 (c110 h) (add 6 (c31 h) (add 27 (c38 h) (add 20 (c37 h) (add 17 (c49 h) (add 2 (c48 h) (add 0 (c69 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c156 : Cut (flags t) 0 4098 := propagate (add 41 (c148 h st hn) (add 3 (c152 h st hn) (add 11 (c154 h st hn) (add 13 (c149 h st hn) (add 10 (c155 h st hn) (add 9 (c3 h) (add 2 (c103 h) (add 20 (c105 h) (add 4 (c77 h st) (add 6 (c28 h) (add 34 (c37 h) (add 0 (c58 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c157 : Cut (flags t) 2048 1048578 := propagate (add 41 (c148 h st hn) (add 13 (c149 h st hn) (add 3 (c151 h st hn) (add 10 (c155 h st hn) (add 12 (c156 h st hn) (add 6 (c28 h) (add 27 (c36 h) (add 34 (c37 h) (add 25 (c52 h) (add 4 (c58 h) (add 18 (c21 h) (add 2 (c77 h st) (add 26 (c84 h st) (add 19 (c74 h st) (add 17 (c71 h st) (add 33 (c95 h) (add 0 (c75 h st) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c158 : Cut (flags t) 17179871232 6 := propagate (add 41 (c148 h st hn) (add 20 (c157 h st hn) (add 13 (c149 h st hn) (add 3 (c151 h st hn) (add 10 (c155 h st hn) (add 12 (c156 h st hn) (add 18 (c21 h) (add 25 (c22 h) (add 27 (c41 h) (add 17 (c71 h st) (add 6 (c30 h) (add 26 (c15 h) (add 4 (c58 h) (add 33 (c95 h) (add 19 (c74 h st) (add 0 (c86 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c159 : Cut (flags t) 2048 6 := propagate (add 41 (c148 h st hn) (add 20 (c157 h st hn) (add 13 (c149 h st hn) (add 3 (c151 h st hn) (add 10 (c155 h st hn) (add 12 (c156 h st hn) (add 34 (c158 h st hn) (add 6 (c31 h) (add 27 (c38 h) (add 17 (c49 h) (add 25 (c90 h) (add 26 (c14 h) (add 18 (c71 h st) (add 19 (c73 h st) (add 4 (c81 h st) (add 0 (c93 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c160 : Cut (flags t) 2048 2 := propagate (add 41 (c148 h st hn) (add 13 (c149 h st hn) (add 20 (c157 h st hn) (add 2 (c159 h st hn) (add 6 (c48 h) (add 27 (c30 h) (add 34 (c31 h) (add 0 (c41 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c161 : Cut (flags t) 1048576 8256 := propagate (add 41 (c148 h st hn) (add 27 (c30 h) (add 34 (c31 h) (add 0 (c41 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c162 : Cut (flags t) 1048576 8194 := propagate (add 41 (c148 h st hn) (add 11 (c160 h st hn) (add 4 (c127 h st) (add 9 (c105 h) (add 10 (c2 h) (add 6 (c161 h st hn) (add 2 (c48 h) (add 34 (c58 h) (add 17 (c69 h st) (add 27 (c38 h) (add 0 (c49 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c163 : Cut (flags t) 0 8194 := propagate (add 41 (c148 h st hn) (add 11 (c160 h st hn) (add 4 (c127 h st) (add 20 (c162 h st hn) (add 6 (c28 h) (add 34 (c37 h) (add 0 (c58 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c164 : Cut (flags t) 17179869184 2 := propagate (add 41 (c148 h st hn) (add 13 (c163 h st hn) (add 9 (c91 h) (add 20 (c87 h) (add 11 (c160 h st hn) (add 27 (c40 h) (add 18 (c111 h) (add 6 (c33 h) (add 4 (c58 h) (add 3 (c61 h st) (add 10 (c63 h st) (add 2 (c77 h st) (add 17 (c65 h st) (add 0 (c9 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c165 : Cut (flags t) 0 2 := propagate (add 41 (c148 h st hn) (add 12 (c156 h st hn) (add 13 (c163 h st hn) (add 20 (c87 h) (add 34 (c164 h st hn) (add 6 (c34 h) (add 27 (c39 h) (add 10 (c45 h) (add 3 (c55 h) (add 25 (c90 h) (add 26 (c92 h) (add 17 (c94 h) (add 0 (c14 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c166 : Cut (flags t) 0 4 := propagate (add 1 (c165 h st hn) (add 0 (c68 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c167 : Cut (flags t) 0 8 := propagate (add 1 (c165 h st hn) (add 0 (c76 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c168 : Cut (flags t) 0 16 := propagate (add 3 (c167 h st hn) (add 0 (c61 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c169 : Cut (flags t) 0 8192 := propagate (add 3 (c167 h st hn) (add 0 (c151 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c170 : Cut (flags t) 64 0 := propagate (add 4 (c168 h st hn) (add 3 (c167 h st hn) (add 2 (c166 h st hn) (add 0 (c98 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c171 : Cut (flags t) 1048576 0 := propagate (add 13 (c169 h st hn) (add 0 (c87 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c172 : Cut (flags t) 0 17179869184 := propagate (add 6 (c170 h st hn) (add 20 (c171 h st hn) (add 41 (c148 h st hn) (add 0 (c34 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c173 : Cut (flags t) 0 134217728 := propagate (add 6 (c170 h st hn) (add 20 (c171 h st hn) (add 41 (c148 h st hn) (add 0 (c33 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c174 : Cut (flags t) 0 0 := propagate (add 27 (c173 h st hn) (add 34 (c172 h st hn) (add 13 (c169 h st hn) (add 0 (c40 h) (nil (flags t)))))) (by decide +kernel)
include h st in
theorem cover : Canon 6 t := by
  by_contra hn
  exact c174 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K6
