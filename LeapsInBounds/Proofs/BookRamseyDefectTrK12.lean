module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K12
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 12 t) (st : Stable 12 t) (hn : ¬ Canon 12 t)
include h in
private theorem c0 : Cut (flags t) 1538 0 := h.colCut 1 0 (by decide +kernel)
include h in
private theorem c1 : Cut (flags t) 9218 0 := h.colCut 1 0 (by decide +kernel)
include h in
private theorem c2 : Cut (flags t) 9728 0 := h.colCut 1 0 (by decide +kernel)
include h in
private theorem c3 : Cut (flags t) 0 918020 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c4 : Cut (flags t) 0 1442308 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c5 : Cut (flags t) 0 1704452 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c6 : Cut (flags t) 0 1835524 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c7 : Cut (flags t) 0 1966084 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c8 : Cut (flags t) 1180160 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c9 : Cut (flags t) 0 100795400 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c10 : Cut (flags t) 0 201458696 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c11 : Cut (flags t) 134218760 0 := h.colCut 3 0 (by decide +kernel)
include h in
private theorem c12 : Cut (flags t) 134348808 0 := h.colCut 3 0 (by decide +kernel)
include h in
private theorem c13 : Cut (flags t) 134349824 0 := h.colCut 3 0 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 0 8623753232 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 0 25770067984 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 0 25803360272 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 0 25803620368 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 0 25803622400 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 0 8657571872 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 0 2207613718560 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 0 2207680303136 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 0 2207680823328 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 0 2207680827392 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 0 17180926016 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 0 2199024312384 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 0 17314095168 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 0 2199157481536 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 0 2216203132992 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 0 17315135552 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c30 : Cut (flags t) 0 2199158521920 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c31 : Cut (flags t) 0 2216204173376 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c32 : Cut (flags t) 0 2216337342528 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 0 17315143680 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c34 : Cut (flags t) 0 2199158530048 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c35 : Cut (flags t) 0 2216204181504 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c36 : Cut (flags t) 0 2216337350656 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c37 : Cut (flags t) 0 2216338391040 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c38 : Cut (flags t) 1056832 0 := h.colCut 6 0 (by decide +kernel)
include h in
private theorem c39 : Cut (flags t) 134225984 0 := h.colCut 6 0 (by decide +kernel)
include h in
private theorem c40 : Cut (flags t) 135266368 0 := h.colCut 6 0 (by decide +kernel)
include h in
private theorem c41 : Cut (flags t) 135274496 0 := h.colCut 6 0 (by decide +kernel)
include h in
private theorem c42 : Cut (flags t) 1048644 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c43 : Cut (flags t) 1057280 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c44 : Cut (flags t) 135397376 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c45 : Cut (flags t) 17181179904 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c46 : Cut (flags t) 2199024828416 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c47 : Cut (flags t) 134217800 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c48 : Cut (flags t) 134226944 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c49 : Cut (flags t) 17347641344 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c50 : Cut (flags t) 2199224582144 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c51 : Cut (flags t) 17179869264 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c52 : Cut (flags t) 17179879424 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c53 : Cut (flags t) 2199023255648 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c54 : Cut (flags t) 2199023267840 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c55 : Cut (flags t) 16 32 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c56 : Cut (flags t) 2048 4144 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c57 : Cut (flags t) 2096 4096 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c58 : Cut (flags t) 268288 524336 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c59 : Cut (flags t) 262192 530432 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c60 : Cut (flags t) 262144 530480 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c61 : Cut (flags t) 33560576 67895344 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c62 : Cut (flags t) 33554480 67901440 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c63 : Cut (flags t) 17179875376 2199124705280 := symCut h.toModel st (![0,1,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c64 : Cut (flags t) 4 512 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c65 : Cut (flags t) 8 1536 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c66 : Cut (flags t) 12 1024 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c67 : Cut (flags t) 16 3584 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c68 : Cut (flags t) 32 7680 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c69 : Cut (flags t) 36 7168 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c70 : Cut (flags t) 96 11776 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c71 : Cut (flags t) 4 8 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c72 : Cut (flags t) 512 1036 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c73 : Cut (flags t) 262144 33555980 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c74 : Cut (flags t) 263680 33554444 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c75 : Cut (flags t) 525824 100663308 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c76 : Cut (flags t) 524288 100664844 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c77 : Cut (flags t) 96 13824 := symCut h.toModel st (![1,0,2,3,5,4,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c78 : Cut (flags t) 24 3072 := symCut h.toModel st (![1,0,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c79 : Cut (flags t) 40 7168 := symCut h.toModel st (![1,0,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c80 : Cut (flags t) 104 11264 := symCut h.toModel st (![1,0,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c81 : Cut (flags t) 275048 33557524 := symCut h.toModel st (![1,0,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c82 : Cut (flags t) 104 13312 := symCut h.toModel st (![1,0,3,2,5,4,6]) (![0,2,1]) (by decide +kernel)
include hn in
private theorem c83 : Cut (flags t) 17180275808 2207849646622 := reject hn (by decide +kernel)
include h in
private theorem c84 : Cut (flags t) 1032 0 := h.momentCut {0,1,3} {0} (1) (by decide +kernel)
include h in
private theorem c85 : Cut (flags t) 17180655616 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c86 : Cut (flags t) 1179648 2199090888704 := h.momentCut {2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c87 : Cut (flags t) 17181442048 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c88 : Cut (flags t) 33698408 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c89 : Cut (flags t) 17213698664 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c90 : Cut (flags t) 17213816832 0 := h.momentCut {2,3,4,6} {2} (1) (by decide +kernel)
include h in
private theorem c91 : Cut (flags t) 537088 0 := h.momentCut {1,2,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c92 : Cut (flags t) 9216 2199090368512 := h.momentCut {1,3,6} {0} (1) (by decide +kernel)
include hn in
private theorem c93 : Cut (flags t) 17214091328 2207815831102 := reject hn (by decide +kernel)
include h in
private theorem c94 : Cut (flags t) 8258 0 := h.momentCut {0,1,6} {0} (1) (by decide +kernel)
include hn in
private theorem c95 : Cut (flags t) 17214091360 2207815831070 := reject hn (by decide +kernel)
include hn in
private theorem c96 : Cut (flags t) 17214092352 2207815830078 := reject hn (by decide +kernel)
include h in
private theorem c97 : Cut (flags t) 17214092384 0 := h.weightCut 0 (by decide +kernel)
include hn in
private theorem c98 : Cut (flags t) 17214477920 2207815444510 := reject hn (by decide +kernel)
include h in
private theorem c99 : Cut (flags t) 17214478952 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c100 : Cut (flags t) 17214479968 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c101 : Cut (flags t) 17180131328 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include hn in
private theorem c102 : Cut (flags t) 17247380576 2207782541854 := reject hn (by decide +kernel)
include h in
private theorem c103 : Cut (flags t) 67514952 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c104 : Cut (flags t) 67122176 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c105 : Cut (flags t) 17180917760 167903232 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include hn in
private theorem c106 : Cut (flags t) 17248160864 2207781761566 := reject hn (by decide +kernel)
include h in
private theorem c107 : Cut (flags t) 68291682 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c108 : Cut (flags t) 1048640 2199023779872 := h.momentCut {0,2,6} {0} (1) (by decide +kernel)
include hn in
private theorem c109 : Cut (flags t) 17248163936 2207781758494 := reject hn (by decide +kernel)
include h in
private theorem c110 : Cut (flags t) 17248163938 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c111 : Cut (flags t) 17248164960 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c112 : Cut (flags t) 1188864 0 := h.momentCut {1,2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c113 : Cut (flags t) 17280532480 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c114 : Cut (flags t) 17180131328 84 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c115 : Cut (flags t) 135267840 0 := h.momentCut {1,2,3,6} {0} (1) (by decide +kernel)
include h in
private theorem c116 : Cut (flags t) 17180917760 84 := h.momentCut {2,4,6} {1} (1) (by decide +kernel)
include h in
private theorem c117 : Cut (flags t) 17381195776 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c118 : Cut (flags t) 25769803776 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include hn in
private theorem c119 : Cut (flags t) 2199057999904 25971922526 := reject hn (by decide +kernel)
include hn in
private theorem c120 : Cut (flags t) 2199057999906 25971922524 := reject hn (by decide +kernel)
include h in
private theorem c121 : Cut (flags t) 2199024566272 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c122 : Cut (flags t) 2199123918848 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c123 : Cut (flags t) 272896 0 := h.momentCut {1,2,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c124 : Cut (flags t) 2199024041984 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c125 : Cut (flags t) 2199158528568 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c126 : Cut (flags t) 2199191027712 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c127 : Cut (flags t) 2207613190144 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include h in
private theorem c128 : Cut (flags t) 2216203124736 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include h st in
private theorem c129 : Cut (flags t) 135267328 786432 := propagate (add 17 (c44 h) (add 3 (c11 h) (add 9 (c115 h) (add 2 (c71 h st) (add 0 (c3 h) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c130 : Cut (flags t) 2199158521856 0 := propagate (add 25 (c126 h) (add 26 (c50 h) (add 34 (c128 h) (add 33 (c127 h) (add 19 (c46 h) (add 18 (c121 h) (add 17 (c44 h) (add 4 (c17 h) (add 11 (c18 h) (add 5 (c55 h st) (add 12 (c57 h st) (add 10 (c129 h st) (add 3 (c9 h) (add 9 (c125 h) (add 0 (c65 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c131 : Cut (flags t) 2199157473280 262144 := propagate (add 20 (c130 h st) (add 25 (c126 h) (add 34 (c128 h) (add 33 (c127 h) (add 4 (c17 h) (add 11 (c18 h) (add 5 (c55 h st) (add 12 (c57 h st) (add 6 (c53 h) (add 13 (c54 h) (add 0 (c24 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c132 : Cut (flags t) 2199157477376 524288 := propagate (add 18 (c131 h st) (add 20 (c130 h st) (add 25 (c126 h) (add 34 (c128 h) (add 33 (c127 h) (add 13 (c54 h) (add 6 (c24 h) (add 5 (c53 h) (add 4 (c55 h st) (add 11 (c58 h st) (add 0 (c16 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c133 : Cut (flags t) 2199157473280 526336 := propagate (add 26 (c50 h) (add 33 (c127 h) (add 12 (c132 h st) (add 5 (c19 h) (add 18 (c131 h st) (add 25 (c126 h) (add 34 (c128 h) (add 4 (c16 h) (add 0 (c59 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st in
private theorem c134 : Cut (flags t) 2199157473280 524288 := propagate (add 18 (c131 h st) (add 20 (c130 h st) (add 25 (c126 h) (add 26 (c50 h) (add 34 (c128 h) (add 33 (c127 h) (add 12 (c132 h st) (add 5 (c19 h) (add 6 (c53 h) (add 13 (c24 h) (add 10 (c48 h) (add 11 (c133 h st) (add 9 (c123 h) (add 2 (c64 h st) (add 3 (c65 h st) (add 0 (c73 h st) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c135 : Cut (flags t) 2199157473280 0 := propagate (add 18 (c131 h st) (add 19 (c134 h st) (add 0 (c124 h) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c136 : Cut (flags t) 2199023517696 0 := propagate (add 27 (c135 h st) (add 34 (c128 h) (add 20 (c121 h) (add 19 (c124 h) (add 6 (c29 h) (add 13 (c33 h) (add 5 (c53 h) (add 12 (c54 h) (add 4 (c55 h st) (add 11 (c56 h st) (add 0 (c60 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c137 : Cut (flags t) 2199023255552 530432 := propagate (add 18 (c136 h st) (add 34 (c128 h) (add 33 (c127 h) (add 4 (c15 h) (add 25 (c18 h) (add 5 (c55 h st) (add 26 (c122 h) (add 0 (c62 h st) (nil (flags t)))))))))) (by decide +kernel)
include hn in
private theorem c138 : Cut (flags t) 2199057999904 25971922524 := propagate (add 1 (c119 hn) (add 0 (c120 hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c139 : Cut (flags t) 2199023255584 528384 := propagate (add 11 (c137 h st) (add 18 (c136 h st) (add 27 (c135 h st) (add 34 (c128 h) (add 33 (c127 h) (add 6 (c53 h) (add 4 (c57 h st) (add 13 (c26 h) (add 20 (c29 h) (add 25 (c17 h) (add 9 (c43 h) (add 26 (c122 h) (add 2 (c64 h st) (add 17 (c3 h) (add 10 (c112 h) (add 3 (c65 h st) (add 0 (c138 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c140 : Cut (flags t) 2199023255552 528384 := propagate (add 11 (c137 h st) (add 5 (c139 h st hn) (add 4 (c55 h st) (add 0 (c56 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c141 : Cut (flags t) 2199023255552 524288 := propagate (add 18 (c136 h st) (add 27 (c135 h st) (add 34 (c128 h) (add 33 (c127 h) (add 12 (c140 h st hn) (add 13 (c54 h) (add 6 (c26 h) (add 5 (c53 h) (add 4 (c55 h st) (add 25 (c17 h) (add 11 (c15 h) (add 26 (c122 h) (add 0 (c61 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c142 : Cut (flags t) 2199023255552 0 := propagate (add 33 (c127 h) (add 34 (c128 h) (add 27 (c135 h st) (add 18 (c136 h st) (add 19 (c141 h st hn) (add 20 (c46 h) (add 6 (c29 h) (add 13 (c33 h) (add 5 (c53 h) (add 12 (c54 h) (add 4 (c55 h st) (add 11 (c15 h) (add 0 (c56 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c143 : Cut (flags t) 0 17314086912 := propagate (add 41 (c142 h st hn) (add 13 (c36 h) (add 20 (c37 h) (add 6 (c32 h) (add 0 (c38 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c144 : Cut (flags t) 8192 17179869184 := propagate (add 41 (c142 h st hn) (add 27 (c143 h st hn) (add 6 (c39 h) (add 20 (c41 h) (add 0 (c31 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c145 : Cut (flags t) 0 17179869184 := propagate (add 41 (c142 h st hn) (add 27 (c143 h st hn) (add 13 (c144 h st hn) (add 20 (c35 h) (add 6 (c28 h) (add 0 (c40 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c146 : Cut (flags t) 8589934592 0 := propagate (add 34 (c145 h st hn) (add 0 (c118 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c147 : Cut (flags t) 524288 100664332 := propagate (add 9 (c76 h st) (add 0 (c72 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c148 : Cut (flags t) 134742016 8 := propagate (add 34 (c145 h st hn) (add 26 (c117 h) (add 25 (c49 h) (add 18 (c85 h) (add 20 (c87 h) (add 2 (c71 h st) (add 10 (c147 h st) (add 17 (c13 h) (add 9 (c75 h st) (add 0 (c4 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c149 : Cut (flags t) 134742016 4096 := propagate (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 34 (c145 h st hn) (add 20 (c87 h) (add 26 (c117 h) (add 5 (c21 h) (add 3 (c148 h st hn) (add 6 (c47 h) (add 10 (c84 h) (add 13 (c25 h) (add 11 (c79 h st) (add 0 (c52 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c150 : Cut (flags t) 32 7168 := propagate (add 2 (c69 h st) (add 9 (c68 h st) (add 3 (c79 h st) (add 0 (c72 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c151 : Cut (flags t) 524288 4096 := propagate (add 34 (c145 h st hn) (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 18 (c85 h) (add 20 (c87 h) (add 27 (c149 h st hn) (add 13 (c34 h) (add 6 (c30 h) (add 11 (c52 h) (add 4 (c51 h) (add 25 (c14 h) (add 26 (c113 h) (add 5 (c21 h) (add 10 (c92 h) (add 0 (c150 h st) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c152 : Cut (flags t) 524320 134220800 := propagate (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 34 (c145 h st hn) (add 12 (c151 h st hn) (add 18 (c85 h) (add 20 (c87 h) (add 13 (c34 h) (add 6 (c30 h) (add 9 (c91 h) (add 1 (c94 h) (add 4 (c51 h) (add 2 (c64 h st) (add 17 (c4 h) (add 3 (c65 h st) (add 25 (c14 h) (add 26 (c113 h) (add 0 (c95 hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c153 : Cut (flags t) 134742016 3072 := propagate (add 34 (c145 h st hn) (add 33 (c146 h st hn) (add 18 (c85 h) (add 25 (c49 h) (add 3 (c148 h st hn) (add 4 (c14 h) (add 0 (c78 h st) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c154 : Cut (flags t) 524288 3072 := propagate (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 34 (c145 h st hn) (add 12 (c151 h st hn) (add 18 (c85 h) (add 20 (c87 h) (add 27 (c153 h st hn) (add 13 (c34 h) (add 6 (c30 h) (add 5 (c152 h st hn) (add 9 (c91 h) (add 1 (c94 h) (add 4 (c51 h) (add 2 (c64 h st) (add 17 (c4 h) (add 3 (c65 h st) (add 25 (c14 h) (add 26 (c113 h) (add 0 (c93 hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c155 : Cut (flags t) 524288 8192 := propagate (add 34 (c145 h st hn) (add 41 (c142 h st hn) (add 20 (c87 h) (add 27 (c34 h) (add 6 (c25 h) (add 3 (c148 h st hn) (add 0 (c47 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c156 : Cut (flags t) 524288 0 := propagate (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 34 (c145 h st hn) (add 20 (c87 h) (add 18 (c85 h) (add 12 (c151 h st hn) (add 13 (c155 h st hn) (add 11 (c52 h) (add 9 (c91 h) (add 10 (c154 h st hn) (add 2 (c64 h st) (add 17 (c4 h) (add 1 (c1 h) (add 27 (c48 h) (add 3 (c84 h) (add 26 (c104 h) (add 6 (c30 h) (add 4 (c51 h) (add 25 (c14 h) (add 5 (c97 h) (add 0 (c96 hn) (nil (flags t))))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c157 : Cut (flags t) 9216 32 := propagate (add 19 (c156 h st hn) (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 12 (c20 h) (add 26 (c22 h) (add 0 (c104 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c158 : Cut (flags t) 5184 135268360 := propagate (add 19 (c156 h st hn) (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 34 (c145 h st hn) (add 13 (c34 h) (add 5 (c157 h st hn) (add 2 (c71 h st) (add 9 (c2 h) (add 18 (c6 h) (add 17 (c5 h) (add 25 (c90 h) (add 1 (c94 h) (add 4 (c51 h) (add 26 (c104 h) (add 0 (c83 hn) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c159 : Cut (flags t) 1088 135268360 := propagate (add 19 (c156 h st hn) (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 34 (c145 h st hn) (add 13 (c34 h) (add 1 (c94 h) (add 4 (c51 h) (add 2 (c71 h st) (add 9 (c2 h) (add 17 (c5 h) (add 18 (c6 h) (add 25 (c90 h) (add 5 (c157 h st hn) (add 12 (c158 h st hn) (add 26 (c23 h) (add 0 (c102 hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c160 : Cut (flags t) 64 135268360 := propagate (add 19 (c156 h st hn) (add 34 (c145 h st hn) (add 2 (c71 h st) (add 10 (c159 h st hn) (add 9 (c72 h st) (add 17 (c5 h) (add 18 (c6 h) (add 25 (c90 h) (add 0 (c73 h st) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c161 : Cut (flags t) 64 134219784 := propagate (add 19 (c156 h st hn) (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 34 (c145 h st hn) (add 2 (c71 h st) (add 4 (c51 h) (add 20 (c160 h st hn) (add 5 (c108 h) (add 13 (c38 h) (add 18 (c45 h) (add 25 (c14 h) (add 26 (c113 h) (add 12 (c23 h) (add 17 (c86 h) (add 10 (c10 h) (add 9 (c3 h) (add 1 (c0 h) (add 0 (c98 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c162 : Cut (flags t) 0 134219784 := propagate (add 41 (c142 h st hn) (add 34 (c145 h st hn) (add 19 (c156 h st hn) (add 2 (c71 h st) (add 6 (c161 h st hn) (add 13 (c27 h) (add 20 (c30 h) (add 9 (c43 h) (add 4 (c116 h) (add 18 (c45 h) (add 17 (c3 h) (add 10 (c67 h st) (add 0 (c112 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c163 : Cut (flags t) 1048584 2048 := propagate (add 34 (c145 h st hn) (add 19 (c156 h st hn) (add 41 (c142 h st hn) (add 10 (c84 h) (add 4 (c78 h st) (add 2 (c66 h st) (add 6 (c116 h) (add 5 (c108 h) (add 13 (c38 h) (add 0 (c80 h st) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c164 : Cut (flags t) 32 134481920 := propagate (add 41 (c142 h st hn) (add 19 (c156 h st hn) (add 33 (c146 h st hn) (add 3 (c162 h st hn) (add 10 (c84 h) (add 12 (c79 h st) (add 20 (c163 h st hn) (add 6 (c30 h) (add 13 (c34 h) (add 9 (c65 h st) (add 4 (c78 h st) (add 2 (c66 h st) (add 17 (c7 h) (add 25 (c14 h) (add 0 (c88 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c165 : Cut (flags t) 275048 3092 := propagate (add 34 (c145 h st hn) (add 25 (c81 h st) (add 0 (c89 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c166 : Cut (flags t) 32 134219776 := propagate (add 41 (c142 h st hn) (add 3 (c162 h st hn) (add 20 (c163 h st hn) (add 6 (c30 h) (add 13 (c34 h) (add 10 (c84 h) (add 9 (c65 h st) (add 4 (c78 h st) (add 2 (c66 h st) (add 12 (c79 h st) (add 18 (c164 h st hn) (add 0 (c165 h st hn) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c167 : Cut (flags t) 0 134219776 := propagate (add 34 (c145 h st hn) (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 19 (c156 h st hn) (add 3 (c162 h st hn) (add 10 (c84 h) (add 4 (c78 h st) (add 9 (c65 h st) (add 20 (c163 h st hn) (add 13 (c34 h) (add 6 (c30 h) (add 5 (c166 h st hn) (add 12 (c20 h) (add 26 (c22 h) (add 25 (c113 h) (add 18 (c14 h) (add 17 (c103 h) (add 0 (c101 h) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c168 : Cut (flags t) 8 2048 := propagate (add 19 (c156 h st hn) (add 34 (c145 h st hn) (add 27 (c167 h st hn) (add 17 (c12 h) (add 6 (c47 h) (add 10 (c84 h) (add 2 (c66 h st) (add 4 (c78 h st) (add 20 (c163 h st hn) (add 18 (c7 h) (add 0 (c114 h) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c169 : Cut (flags t) 0 2128 := propagate (add 33 (c146 h st hn) (add 34 (c145 h st hn) (add 3 (c168 h st hn) (add 2 (c71 h st) (add 27 (c167 h st hn) (add 25 (c49 h) (add 18 (c14 h) (add 0 (c114 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c170 : Cut (flags t) 16 3072 := propagate (add 3 (c168 h st hn) (add 2 (c71 h st) (add 9 (c72 h st) (add 0 (c67 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c171 : Cut (flags t) 135267328 0 := propagate (add 34 (c145 h st hn) (add 19 (c156 h st hn) (add 18 (c129 h st) (add 0 (c45 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c172 : Cut (flags t) 0 2112 := propagate (add 41 (c142 h st hn) (add 27 (c167 h st hn) (add 4 (c169 h st hn) (add 10 (c170 h st hn) (add 13 (c48 h) (add 20 (c25 h) (add 0 (c171 h st hn) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c173 : Cut (flags t) 1024 2048 := propagate (add 33 (c146 h st hn) (add 34 (c145 h st hn) (add 19 (c156 h st hn) (add 27 (c167 h st hn) (add 25 (c49 h) (add 6 (c172 h st hn) (add 4 (c51 h) (add 18 (c14 h) (add 20 (c40 h) (add 3 (c168 h st hn) (add 2 (c71 h st) (add 17 (c13 h) (add 9 (c74 h st) (add 0 (c5 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c174 : Cut (flags t) 0 2048 := propagate (add 34 (c145 h st hn) (add 19 (c156 h st hn) (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 27 (c167 h st hn) (add 26 (c117 h) (add 5 (c22 h) (add 3 (c168 h st hn) (add 2 (c71 h st) (add 6 (c172 h st hn) (add 13 (c39 h) (add 10 (c173 h st hn) (add 9 (c72 h st) (add 0 (c70 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c175 : Cut (flags t) 8192 0 := propagate (add 11 (c174 h st hn) (add 34 (c145 h st hn) (add 0 (c52 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c176 : Cut (flags t) 134217728 1049600 := propagate (add 34 (c145 h st hn) (add 13 (c175 h st hn) (add 41 (c142 h st hn) (add 19 (c156 h st hn) (add 25 (c49 h) (add 6 (c25 h) (add 3 (c47 h) (add 2 (c71 h st) (add 9 (c72 h st) (add 18 (c6 h) (add 0 (c73 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c177 : Cut (flags t) 134217728 1024 := propagate (add 33 (c146 h st hn) (add 19 (c156 h st hn) (add 41 (c142 h st hn) (add 11 (c174 h st hn) (add 34 (c145 h st hn) (add 26 (c117 h) (add 12 (c23 h) (add 5 (c22 h) (add 25 (c49 h) (add 20 (c176 h st hn) (add 6 (c40 h) (add 17 (c44 h) (add 18 (c45 h) (add 3 (c9 h) (add 4 (c63 h st) (add 2 (c66 h st) (add 0 (c116 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c178 : Cut (flags t) 134217728 0 := propagate (add 34 (c145 h st hn) (add 19 (c156 h st hn) (add 25 (c49 h) (add 10 (c177 h st hn) (add 3 (c84 h) (add 17 (c13 h) (add 20 (c171 h st hn) (add 2 (c71 h st) (add 9 (c5 h) (add 18 (c7 h) (add 0 (c74 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c179 : Cut (flags t) 0 1048576 := propagate (add 27 (c178 h st hn) (add 41 (c142 h st hn) (add 13 (c175 h st hn) (add 0 (c34 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c180 : Cut (flags t) 0 64 := propagate (add 27 (c178 h st hn) (add 41 (c142 h st hn) (add 13 (c175 h st hn) (add 0 (c27 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c181 : Cut (flags t) 0 32 := propagate (add 20 (c179 h st hn) (add 41 (c142 h st hn) (add 19 (c156 h st hn) (add 6 (c180 h st hn) (add 0 (c108 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c182 : Cut (flags t) 262144 0 := propagate (add 20 (c179 h st hn) (add 34 (c145 h st hn) (add 0 (c45 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c183 : Cut (flags t) 4 0 := propagate (add 6 (c180 h st hn) (add 20 (c179 h st hn) (add 0 (c42 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c184 : Cut (flags t) 16 0 := propagate (add 6 (c180 h st hn) (add 34 (c145 h st hn) (add 0 (c51 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c185 : Cut (flags t) 1024 33554432 := propagate (add 2 (c183 h st hn) (add 4 (c184 h st hn) (add 13 (c175 h st hn) (add 18 (c182 h st hn) (add 19 (c156 h st hn) (add 27 (c178 h st hn) (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 34 (c145 h st hn) (add 20 (c179 h st hn) (add 6 (c180 h st hn) (add 11 (c174 h st hn) (add 5 (c181 h st hn) (add 3 (c84 h) (add 17 (c105 h) (add 9 (c8 h) (add 26 (c86 h) (add 1 (c107 h) (add 12 (c111 h) (add 0 (c106 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c186 : Cut (flags t) 1024 0 := propagate (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 34 (c145 h st hn) (add 20 (c179 h st hn) (add 11 (c174 h st hn) (add 6 (c180 h st hn) (add 5 (c181 h st hn) (add 2 (c183 h st hn) (add 19 (c156 h st hn) (add 18 (c182 h st hn) (add 25 (c185 h st hn) (add 26 (c113 h) (add 12 (c23 h) (add 17 (c86 h) (add 9 (c100 h) (add 0 (c3 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c187 : Cut (flags t) 0 8 := propagate (add 2 (c183 h st hn) (add 4 (c184 h st hn) (add 10 (c186 h st hn) (add 13 (c175 h st hn) (add 18 (c182 h st hn) (add 19 (c156 h st hn) (add 27 (c178 h st hn) (add 33 (c146 h st hn) (add 41 (c142 h st hn) (add 34 (c145 h st hn) (add 20 (c179 h st hn) (add 6 (c180 h st hn) (add 11 (c174 h st hn) (add 5 (c181 h st hn) (add 9 (c72 h st) (add 17 (c3 h) (add 12 (c77 h st) (add 26 (c86 h) (add 1 (c110 h) (add 25 (c113 h) (add 0 (c109 hn) (nil (flags t))))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c188 : Cut (flags t) 0 512 := propagate (add 3 (c187 h st hn) (add 10 (c186 h st hn) (add 0 (c65 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c189 : Cut (flags t) 0 4096 := propagate (add 3 (c187 h st hn) (add 6 (c180 h st hn) (add 10 (c186 h st hn) (add 13 (c175 h st hn) (add 5 (c181 h st hn) (add 0 (c82 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c190 : Cut (flags t) 33554432 0 := propagate (add 9 (c188 h st hn) (add 6 (c180 h st hn) (add 3 (c187 h st hn) (add 11 (c174 h st hn) (add 12 (c189 h st hn) (add 5 (c181 h st hn) (add 20 (c179 h st hn) (add 34 (c145 h st hn) (add 0 (c99 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c191 : Cut (flags t) 131072 0 := propagate (add 9 (c188 h st hn) (add 20 (c179 h st hn) (add 0 (c8 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c192 : Cut (flags t) 0 0 := propagate (add 17 (c191 h st hn) (add 25 (c190 h st hn) (add 27 (c178 h st hn) (add 20 (c179 h st hn) (add 34 (c145 h st hn) (add 0 (c105 h) (nil (flags t)))))))) (by decide +kernel)
include h st in
theorem cover : Canon 12 t := by
  by_contra hn
  exact c192 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K12
