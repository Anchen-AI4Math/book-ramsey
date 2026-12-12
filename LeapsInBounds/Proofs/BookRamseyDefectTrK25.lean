module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K25
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 25 t) (st : Stable 25 t) (hn : ¬ Canon 25 t)
include h in
private theorem c0 : Cut (flags t) 0 62 := h.rowCut 0 (by decide +kernel)
include h in
private theorem c1 : Cut (flags t) 0 122 := h.rowCut 0 (by decide +kernel)
include h in
private theorem c2 : Cut (flags t) 0 124 := h.rowCut 0 (by decide +kernel)
include h in
private theorem c3 : Cut (flags t) 0 7682 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c4 : Cut (flags t) 0 11778 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c5 : Cut (flags t) 0 13826 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c6 : Cut (flags t) 0 14850 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c7 : Cut (flags t) 0 15362 := h.rowCut 1 (by decide +kernel)
include h in
private theorem c8 : Cut (flags t) 0 1442308 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c9 : Cut (flags t) 0 1704452 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c10 : Cut (flags t) 0 1835524 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c11 : Cut (flags t) 0 1966084 := h.rowCut 2 (by decide +kernel)
include h in
private theorem c12 : Cut (flags t) 393728 0 := h.colCut 2 0 (by decide +kernel)
include h in
private theorem c13 : Cut (flags t) 0 100795400 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 0 167904264 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 0 234882056 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 132104 0 := h.colCut 3 0 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 33686528 0 := h.colCut 3 0 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 0 25803622400 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 264208 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 33556496 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 33816592 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 33818624 0 := h.colCut 4 0 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 0 2207680823328 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 0 2207680827392 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 2199023783936 0 := h.colCut 5 1 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 2207680299008 0 := h.colCut 5 2 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 1056832 0 := h.colCut 6 1 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 2199023263808 0 := h.colCut 6 1 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 2199024304192 0 := h.colCut 6 1 (by decide +kernel)
include h in
private theorem c30 : Cut (flags t) 518 0 := h.pairCut 0 1 (by decide +kernel)
include h in
private theorem c31 : Cut (flags t) 132608 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c32 : Cut (flags t) 264704 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 528896 0 := h.pairCut 1 2 (by decide +kernel)
include h in
private theorem c34 : Cut (flags t) 17347641344 0 := h.pairCut 3 4 (by decide +kernel)
include h in
private theorem c35 : Cut (flags t) 201338976 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c36 : Cut (flags t) 2199023255648 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c37 : Cut (flags t) 2199224582144 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c38 : Cut (flags t) 32 64 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c39 : Cut (flags t) 4192 8192 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c40 : Cut (flags t) 524384 1060864 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c41 : Cut (flags t) 8 16 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c42 : Cut (flags t) 1024 2072 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c43 : Cut (flags t) 131096 265216 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c44 : Cut (flags t) 131072 265240 := symCut h.toModel st (![0,1,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c45 : Cut (flags t) 2 4 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c46 : Cut (flags t) 1024 131078 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c47 : Cut (flags t) 3072 262150 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c48 : Cut (flags t) 2048 393222 := symCut h.toModel st (![0,2,1,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c49 : Cut (flags t) 4 512 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c50 : Cut (flags t) 8 1536 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c51 : Cut (flags t) 16 3584 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c52 : Cut (flags t) 8792057952 17181053958 := symCut h.toModel st (![0,2,1,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c53 : Cut (flags t) 10240 1835038 := symCut h.toModel st (![0,2,1,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c54 : Cut (flags t) 67241984 8591782942 := symCut h.toModel st (![0,2,1,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c55 : Cut (flags t) 530512 1058348 := symCut h.toModel st (![1,0,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c56 : Cut (flags t) 68687952 134227500 := symCut h.toModel st (![1,0,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c57 : Cut (flags t) 48 6656 := symCut h.toModel st (![1,0,2,4,3,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c58 : Cut (flags t) 8 32 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c59 : Cut (flags t) 16 96 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c60 : Cut (flags t) 1104 4136 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c61 : Cut (flags t) 2128 12328 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c62 : Cut (flags t) 136272 534568 := symCut h.toModel st (![0,1,2,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c63 : Cut (flags t) 67774560 17181185054 := symCut h.toModel st (![0,2,1,4,3,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c64 : Cut (flags t) 4176 1703982 := symCut h.toModel st (![0,2,1,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c65 : Cut (flags t) 33689680 2199025101870 := symCut h.toModel st (![0,2,1,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c66 : Cut (flags t) 167907408 8591780910 := symCut h.toModel st (![0,2,1,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h st in
private theorem c67 : Cut (flags t) 16 1573376 := symCut h.toModel st (![2,1,0,5,6,3,4]) (![1,0,2]) (by decide +kernel)
include h in
private theorem c68 : Cut (flags t) 396288 0 := h.momentCut {1,2,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c69 : Cut (flags t) 660480 46 := h.momentCut {1,2,3,5} ∅ (1) (by decide +kernel)
include h in
private theorem c70 : Cut (flags t) 8768 0 := h.momentCut {0,1,2,6} {1} (1) (by decide +kernel)
include h in
private theorem c71 : Cut (flags t) 96 25769803792 := h.momentCut {0,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c72 : Cut (flags t) 8256 134218760 := h.momentCut {0,1,6} {1} (1) (by decide +kernel)
include h in
private theorem c73 : Cut (flags t) 1049152 0 := h.momentCut {0,1,2,6} {1} (1) (by decide +kernel)
include hn in
private theorem c74 : Cut (flags t) 68294736 2224961627694 := reject hn (by decide +kernel)
include h in
private theorem c75 : Cut (flags t) 10320 1311236 := h.momentCut {0,1,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c76 : Cut (flags t) 135921664 0 := h.momentCut {2,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c77 : Cut (flags t) 516 0 := h.momentCut {0,1,2} {0,1} (1) (by decide +kernel)
include h in
private theorem c78 : Cut (flags t) 2576 0 := h.momentCut {0,1,2,4} {0} (1) (by decide +kernel)
include h in
private theorem c79 : Cut (flags t) 8657049600 0 := h.momentCut {1,3,4,5} ∅ (1) (by decide +kernel)
include h in
private theorem c80 : Cut (flags t) 2560 17180925952 := h.momentCut {1,2,4} {0} (1) (by decide +kernel)
include hn in
private theorem c81 : Cut (flags t) 8724288080 2216305634350 := reject hn (by decide +kernel)
include hn in
private theorem c82 : Cut (flags t) 8724555872 2216305366558 := reject hn (by decide +kernel)
include h in
private theorem c83 : Cut (flags t) 12384 0 := h.momentCut {0,1,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c84 : Cut (flags t) 8724818016 2216305104414 := reject hn (by decide +kernel)
include h in
private theorem c85 : Cut (flags t) 8725080160 0 := h.weightCut 1 (by decide +kernel)
include h in
private theorem c86 : Cut (flags t) 135397440 0 := h.momentCut {0,2,3,6} ∅ (1) (by decide +kernel)
include h in
private theorem c87 : Cut (flags t) 8758372448 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c88 : Cut (flags t) 67244544 46 := h.momentCut {1,2,3,5} ∅ (1) (by decide +kernel)
include h in
private theorem c89 : Cut (flags t) 8791664736 0 := h.weightCut 2 (by decide +kernel)
include h in
private theorem c90 : Cut (flags t) 17180917840 0 := h.momentCut {0,2,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c91 : Cut (flags t) 17314097152 0 := h.momentCut {1,3,4,6} ∅ (1) (by decide +kernel)
include h in
private theorem c92 : Cut (flags t) 25769803776 1835008 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c93 : Cut (flags t) 33685504 17315135488 := h.momentCut {2,3,4} {0} (1) (by decide +kernel)
include h in
private theorem c94 : Cut (flags t) 2207613190144 1835008 := h.momentCut {4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c95 : Cut (flags t) 2216203124816 0 := h.momentCut {0,4,5,6} ∅ (1) (by decide +kernel)
include h st in
private theorem c96 : Cut (flags t) 6 0 := propagate (add 9 (c30 h) (add 0 (c49 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c97 : Cut (flags t) 0 120 := propagate (add 1 (c1 h) (add 2 (c2 h) (add 0 (c96 h st) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c98 : Cut (flags t) 0 64 := propagate (add 5 (c38 h st) (add 3 (c58 h st) (add 4 (c59 h st) (add 0 (c97 h st) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c99 : Cut (flags t) 4 0 := propagate (add 9 (c49 h st) (add 0 (c77 h) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c100 : Cut (flags t) 2 0 := propagate (add 2 (c99 h st) (add 0 (c45 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c101 : Cut (flags t) 2199056810496 134217728 := propagate (add 6 (c98 h st) (add 2 (c99 h st) (add 1 (c100 h st) (add 13 (c28 h) (add 20 (c29 h) (add 5 (c36 h) (add 3 (c58 h st) (add 4 (c0 h) (add 34 (c95 h) (add 11 (c80 h) (add 18 (c21 h) (add 17 (c93 h) (add 19 (c11 h) (add 10 (c46 h st) (add 12 (c33 h) (add 0 (c7 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c102 : Cut (flags t) 2199023256064 8724152320 := propagate (add 6 (c98 h st) (add 2 (c99 h st) (add 1 (c100 h st) (add 13 (c28 h) (add 20 (c29 h) (add 5 (c36 h) (add 3 (c58 h st) (add 4 (c0 h) (add 34 (c95 h) (add 11 (c80 h) (add 25 (c101 h st) (add 18 (c18 h) (add 17 (c12 h) (add 10 (c46 h st) (add 0 (c14 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c103 : Cut (flags t) 2199023256064 8623489024 := propagate (add 6 (c98 h st) (add 2 (c99 h st) (add 1 (c100 h st) (add 27 (c102 h st) (add 26 (c37 h) (add 13 (c28 h) (add 20 (c29 h) (add 5 (c36 h) (add 3 (c58 h st) (add 4 (c0 h) (add 34 (c95 h) (add 11 (c80 h) (add 18 (c18 h) (add 17 (c12 h) (add 10 (c46 h st) (add 0 (c13 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c104 : Cut (flags t) 2199023256064 393216 := propagate (add 6 (c98 h st) (add 2 (c99 h st) (add 1 (c100 h st) (add 13 (c28 h) (add 20 (c29 h) (add 5 (c36 h) (add 3 (c58 h st) (add 4 (c0 h) (add 34 (c95 h) (add 11 (c80 h) (add 10 (c46 h st) (add 19 (c11 h) (add 12 (c7 h) (add 0 (c33 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c105 : Cut (flags t) 2199023256064 8589934592 := propagate (add 2 (c99 h st) (add 1 (c100 h st) (add 6 (c98 h st) (add 13 (c28 h) (add 20 (c29 h) (add 5 (c36 h) (add 3 (c58 h st) (add 4 (c0 h) (add 34 (c95 h) (add 11 (c80 h) (add 27 (c102 h st) (add 25 (c103 h st) (add 18 (c21 h) (add 17 (c104 h st) (add 10 (c31 h) (add 12 (c7 h) (add 19 (c25 h) (add 0 (c66 h st) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c106 : Cut (flags t) 2199023256064 262144 := propagate (add 2 (c99 h st) (add 6 (c98 h st) (add 1 (c100 h st) (add 33 (c105 h st) (add 13 (c28 h) (add 20 (c29 h) (add 5 (c36 h) (add 3 (c58 h st) (add 4 (c0 h) (add 34 (c95 h) (add 11 (c80 h) (add 17 (c104 h st) (add 19 (c94 h) (add 10 (c31 h) (add 12 (c33 h) (add 0 (c7 h) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c107 : Cut (flags t) 2199023256064 0 := propagate (add 6 (c98 h st) (add 2 (c99 h st) (add 1 (c100 h st) (add 5 (c36 h) (add 3 (c58 h st) (add 4 (c0 h) (add 33 (c105 h st) (add 26 (c26 h) (add 18 (c106 h st) (add 17 (c12 h) (add 25 (c21 h) (add 10 (c46 h st) (add 0 (c13 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c108 : Cut (flags t) 2199023255552 0 := propagate (add 2 (c99 h st) (add 6 (c98 h st) (add 1 (c100 h st) (add 20 (c29 h) (add 13 (c28 h) (add 5 (c36 h) (add 3 (c58 h st) (add 4 (c0 h) (add 9 (c107 h st) (add 19 (c67 h st) (add 12 (c25 h) (add 10 (c60 h st) (add 11 (c61 h st) (add 0 (c3 h) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c109 : Cut (flags t) 262160 1536 := propagate (add 11 (c19 h) (add 0 (c51 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c110 : Cut (flags t) 201326624 3584 := propagate (add 1 (c100 h st) (add 6 (c98 h st) (add 13 (c4 h) (add 12 (c3 h) (add 0 (c35 h) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c111 : Cut (flags t) 201596928 131584 := propagate (add 2 (c99 h st) (add 1 (c100 h st) (add 6 (c98 h st) (add 10 (c46 h st) (add 3 (c50 h st) (add 4 (c109 h st) (add 5 (c0 h) (add 11 (c110 h st) (add 20 (c27 h) (add 12 (c35 h) (add 34 (c91 h) (add 19 (c9 h) (add 33 (c71 h) (add 0 (c52 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st in
private theorem c112 : Cut (flags t) 262144 33686016 := propagate (add 2 (c99 h st) (add 6 (c98 h st) (add 1 (c100 h st) (add 10 (c46 h st) (add 3 (c50 h st) (add 27 (c14 h) (add 26 (c13 h) (add 4 (c109 h st) (add 5 (c0 h) (add 13 (c111 h st) (add 12 (c39 h st) (add 0 (c5 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st in
private theorem c113 : Cut (flags t) 32 9728 := propagate (add 6 (c98 h st) (add 1 (c100 h st) (add 12 (c39 h st) (add 0 (c5 h) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c114 : Cut (flags t) 67502080 1536 := propagate (add 1 (c100 h st) (add 2 (c99 h st) (add 6 (c98 h st) (add 3 (c50 h st) (add 4 (c109 h st) (add 5 (c0 h) (add 13 (c113 h st) (add 27 (c72 h) (add 11 (c110 h st) (add 33 (c89 h) (add 34 (c91 h) (add 0 (c71 h) (nil (flags t)))))))))))))) (by decide +kernel)
include h st hn in
private theorem c115 : Cut (flags t) 8724555808 17281586712 := propagate (add 6 (c98 h st) (add 41 (c108 h st) (add 1 (c100 h st) (add 2 (c99 h st) (add 19 (c82 hn) (add 0 (c85 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c116 : Cut (flags t) 262144 33555968 := propagate (add 2 (c99 h st) (add 1 (c100 h st) (add 6 (c98 h st) (add 17 (c112 h st) (add 3 (c50 h st) (add 4 (c109 h st) (add 5 (c0 h) (add 13 (c113 h st) (add 20 (c27 h) (add 27 (c72 h) (add 12 (c83 h) (add 26 (c114 h st) (add 11 (c3 h) (add 34 (c91 h) (add 33 (c71 h) (add 0 (c115 h st hn) (nil (flags t)))))))))))))))))) (by decide +kernel)
include h st in
private theorem c117 : Cut (flags t) 8240 2560 := propagate (add 6 (c98 h st) (add 12 (c57 h st) (add 0 (c83 h) (nil (flags t))))) (by decide +kernel)
include h st in
private theorem c118 : Cut (flags t) 140288 2560 := propagate (add 6 (c98 h st) (add 1 (c100 h st) (add 2 (c99 h st) (add 3 (c16 h) (add 4 (c42 h st) (add 20 (c27 h) (add 19 (c67 h st) (add 5 (c117 h st) (add 12 (c60 h st) (add 0 (c69 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c119 : Cut (flags t) 136208 10280 := propagate (add 2 (c99 h st) (add 1 (c100 h st) (add 6 (c98 h st) (add 19 (c62 h st) (add 0 (c69 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c120 : Cut (flags t) 262144 33554944 := propagate (add 6 (c98 h st) (add 1 (c100 h st) (add 17 (c112 h st) (add 10 (c116 h st hn) (add 3 (c16 h) (add 11 (c68 h) (add 4 (c42 h st) (add 13 (c118 h st) (add 12 (c6 h) (add 5 (c39 h st) (add 0 (c119 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st in
private theorem c121 : Cut (flags t) 1024 262656 := propagate (add 2 (c99 h st) (add 1 (c100 h st) (add 6 (c98 h st) (add 17 (c46 h st) (add 11 (c47 h st) (add 3 (c16 h) (add 4 (c42 h st) (add 13 (c118 h st) (add 12 (c6 h) (add 5 (c39 h st) (add 0 (c119 h st) (nil (flags t))))))))))))) (by decide +kernel)
include h st hn in
private theorem c122 : Cut (flags t) 524304 33563136 := propagate (add 1 (c100 h st) (add 2 (c99 h st) (add 6 (c98 h st) (add 18 (c120 h st hn) (add 10 (c121 h st) (add 5 (c113 h st) (add 12 (c5 h) (add 11 (c51 h st) (add 17 (c48 h st) (add 3 (c50 h st) (add 20 (c55 h st) (add 27 (c76 h) (add 26 (c15 h) (add 0 (c56 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c123 : Cut (flags t) 16 33563136 := propagate (add 2 (c99 h st) (add 1 (c100 h st) (add 41 (c108 h st) (add 6 (c98 h st) (add 18 (c120 h st hn) (add 10 (c121 h st) (add 11 (c51 h st) (add 17 (c48 h st) (add 3 (c50 h st) (add 12 (c5 h) (add 5 (c113 h st) (add 19 (c122 h st hn) (add 20 (c10 h) (add 34 (c90 h) (add 27 (c86 h) (add 26 (c15 h) (add 33 (c79 h) (add 0 (c74 hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c124 : Cut (flags t) 16 33554944 := propagate (add 2 (c99 h st) (add 6 (c98 h st) (add 18 (c120 h st hn) (add 10 (c121 h st) (add 11 (c51 h st) (add 13 (c123 h st hn) (add 20 (c27 h) (add 0 (c75 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c125 : Cut (flags t) 0 33554944 := propagate (add 6 (c98 h st) (add 41 (c108 h st) (add 1 (c100 h st) (add 2 (c99 h st) (add 18 (c120 h st hn) (add 10 (c121 h st) (add 3 (c50 h st) (add 4 (c124 h st hn) (add 5 (c0 h) (add 13 (c113 h st) (add 12 (c83 h) (add 20 (c27 h) (add 27 (c72 h) (add 11 (c3 h) (add 17 (c8 h) (add 19 (c10 h) (add 34 (c91 h) (add 33 (c71 h) (add 26 (c63 h st) (add 0 (c84 hn) (nil (flags t)))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c126 : Cut (flags t) 0 1552 := propagate (add 2 (c99 h st) (add 1 (c100 h st) (add 6 (c98 h st) (add 3 (c50 h st) (add 25 (c125 h st hn) (add 5 (c0 h) (add 13 (c113 h st) (add 12 (c83 h) (add 20 (c27 h) (add 27 (c72 h) (add 11 (c3 h) (add 34 (c34 h) (add 18 (c22 h) (add 19 (c53 h st) (add 17 (c48 h st) (add 33 (c71 h) (add 0 (c87 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c127 : Cut (flags t) 0 1536 := propagate (add 25 (c125 h st hn) (add 4 (c126 h st hn) (add 11 (c51 h st) (add 0 (c20 h) (nil (flags t)))))) (by decide +kernel)
include h st in
private theorem c128 : Cut (flags t) 33555456 0 := propagate (add 1 (c100 h st) (add 2 (c99 h st) (add 17 (c17 h) (add 0 (c46 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c129 : Cut (flags t) 0 512 := propagate (add 25 (c125 h st hn) (add 10 (c127 h st hn) (add 0 (c128 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c130 : Cut (flags t) 8192 0 := propagate (add 9 (c129 h st hn) (add 6 (c98 h st) (add 0 (c70 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c131 : Cut (flags t) 1048576 0 := propagate (add 9 (c129 h st hn) (add 6 (c98 h st) (add 0 (c73 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c132 : Cut (flags t) 1024 0 := propagate (add 9 (c129 h st hn) (add 2 (c99 h st) (add 1 (c100 h st) (add 17 (c31 h) (add 0 (c46 h st) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c133 : Cut (flags t) 4112 655392 := propagate (add 6 (c98 h st) (add 20 (c131 h st hn) (add 2 (c99 h st) (add 1 (c100 h st) (add 3 (c64 h st) (add 0 (c58 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c134 : Cut (flags t) 16 131072 := propagate (add 1 (c100 h st) (add 10 (c132 h st hn) (add 9 (c129 h st hn) (add 6 (c98 h st) (add 13 (c130 h st hn) (add 11 (c78 h) (add 12 (c7 h) (add 19 (c33 h) (add 5 (c39 h st) (add 0 (c133 h st hn) (nil (flags t)))))))))))) (by decide +kernel)
include h st hn in
private theorem c135 : Cut (flags t) 0 131072 := propagate (add 6 (c98 h st) (add 1 (c100 h st) (add 10 (c132 h st hn) (add 13 (c130 h st hn) (add 2 (c99 h st) (add 20 (c131 h st hn) (add 9 (c129 h st hn) (add 4 (c134 h st hn) (add 3 (c41 h st) (add 5 (c0 h) (add 12 (c39 h st) (add 19 (c40 h st) (add 11 (c7 h) (add 18 (c11 h) (add 0 (c32 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c136 : Cut (flags t) 262144 0 := propagate (add 17 (c135 h st hn) (add 9 (c129 h st hn) (add 0 (c12 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c137 : Cut (flags t) 0 24 := propagate (add 17 (c135 h st hn) (add 20 (c131 h st hn) (add 18 (c136 h st hn) (add 13 (c130 h st hn) (add 2 (c99 h st) (add 10 (c132 h st hn) (add 1 (c100 h st) (add 41 (c108 h st) (add 9 (c129 h st hn) (add 6 (c98 h st) (add 5 (c0 h) (add 11 (c44 h st) (add 12 (c39 h st) (add 19 (c40 h st) (add 34 (c80 h) (add 33 (c92 h) (add 26 (c24 h) (add 0 (c54 h st) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c138 : Cut (flags t) 0 16 := propagate (add 3 (c41 h st) (add 0 (c137 h st hn) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c139 : Cut (flags t) 2048 0 := propagate (add 4 (c138 h st hn) (add 9 (c129 h st hn) (add 0 (c78 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c140 : Cut (flags t) 8 0 := propagate (add 4 (c138 h st hn) (add 18 (c136 h st hn) (add 11 (c139 h st hn) (add 10 (c132 h st hn) (add 17 (c135 h st hn) (add 0 (c43 h st) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c141 : Cut (flags t) 0 4096 := propagate (add 11 (c139 h st hn) (add 13 (c130 h st hn) (add 10 (c132 h st hn) (add 1 (c100 h st) (add 0 (c7 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c142 : Cut (flags t) 524288 0 := propagate (add 12 (c141 h st hn) (add 9 (c129 h st hn) (add 0 (c33 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c143 : Cut (flags t) 32 0 := propagate (add 12 (c141 h st hn) (add 13 (c130 h st hn) (add 6 (c98 h st) (add 0 (c39 h st) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c144 : Cut (flags t) 67108864 0 := propagate (add 12 (c141 h st hn) (add 9 (c129 h st hn) (add 17 (c135 h st hn) (add 2 (c99 h st) (add 5 (c143 h st hn) (add 3 (c140 h st hn) (add 1 (c100 h st) (add 0 (c88 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c145 : Cut (flags t) 0 8589934592 := propagate (add 26 (c144 h st hn) (add 41 (c108 h st) (add 19 (c142 h st hn) (add 5 (c143 h st hn) (add 0 (c23 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c146 : Cut (flags t) 17179869184 0 := propagate (add 33 (c145 h st hn) (add 20 (c131 h st hn) (add 19 (c142 h st hn) (add 18 (c136 h st hn) (add 0 (c92 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c147 : Cut (flags t) 0 33554432 := propagate (add 2 (c99 h st) (add 3 (c140 h st hn) (add 5 (c143 h st hn) (add 10 (c132 h st hn) (add 11 (c139 h st hn) (add 1 (c100 h st) (add 13 (c130 h st hn) (add 18 (c136 h st hn) (add 19 (c142 h st hn) (add 20 (c131 h st hn) (add 33 (c145 h st hn) (add 12 (c141 h st hn) (add 17 (c135 h st hn) (add 41 (c108 h st) (add 26 (c144 h st hn) (add 34 (c146 h st hn) (add 9 (c129 h st hn) (add 4 (c138 h st hn) (add 6 (c98 h st) (add 27 (c15 h) (add 0 (c81 hn) (nil (flags t))))))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c148 : Cut (flags t) 0 0 := propagate (add 19 (c142 h st hn) (add 12 (c141 h st hn) (add 6 (c98 h st) (add 4 (c138 h st hn) (add 25 (c147 h st hn) (add 41 (c108 h st) (add 17 (c135 h st hn) (add 20 (c131 h st hn) (add 18 (c136 h st hn) (add 13 (c130 h st hn) (add 1 (c100 h st) (add 11 (c139 h st hn) (add 10 (c132 h st hn) (add 5 (c143 h st hn) (add 3 (c140 h st hn) (add 2 (c99 h st) (add 0 (c65 h st) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st in
theorem cover : Canon 25 t := by
  by_contra hn
  exact c148 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K25
