module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K7
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 7 t) (st : Stable 7 t) (hn : ¬ Canon 7 t)
include h in
private theorem c0 : Cut (flags t) 98 0 := h.colCut 0 0 (by decide +kernel)
include h in
private theorem c1 : Cut (flags t) 0 8623753232 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c2 : Cut (flags t) 0 17213687824 := h.rowCut 4 (by decide +kernel)
include h in
private theorem c3 : Cut (flags t) 0 2199023783968 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c4 : Cut (flags t) 0 2199090368544 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c5 : Cut (flags t) 0 2207613194272 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c6 : Cut (flags t) 0 2199090888736 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c7 : Cut (flags t) 0 2207613714464 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c8 : Cut (flags t) 0 2207680299040 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c9 : Cut (flags t) 0 2199090892800 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c10 : Cut (flags t) 0 2207613718528 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c11 : Cut (flags t) 0 2207680303104 := h.rowCut 5 (by decide +kernel)
include h in
private theorem c12 : Cut (flags t) 0 2199157481536 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c13 : Cut (flags t) 0 2199158521920 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 0 2216204173376 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 0 2216337342528 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 0 2199158530048 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 0 2216204181504 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 0 2216337350656 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 0 2216338391040 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 134227016 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 8589934640 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 8589940736 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 8590721024 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 8690597888 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 17179869264 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 17179879424 0 := h.pairCut 4 6 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 12384 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 1572960 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 201326688 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c30 : Cut (flags t) 1585152 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c31 : Cut (flags t) 201338880 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c32 : Cut (flags t) 202899456 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 2199023255552 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c34 : Cut (flags t) 32 64 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c35 : Cut (flags t) 4192 8192 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c36 : Cut (flags t) 4 512 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c37 : Cut (flags t) 8 1536 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c38 : Cut (flags t) 20 3072 := symCut h.toModel st (![1,0,2,3,4,5,6]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c39 : Cut (flags t) 4 8 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c40 : Cut (flags t) 512 1036 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c41 : Cut (flags t) 525824 100663308 := symCut h.toModel st (![0,1,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h st in
private theorem c42 : Cut (flags t) 24 3072 := symCut h.toModel st (![1,0,3,2,4,5,6]) (![0,2,1]) (by decide +kernel)
include h in
private theorem c43 : Cut (flags t) 8657043456 917504 := h.momentCut {3,4,5} {2} (1) (by decide +kernel)
include h in
private theorem c44 : Cut (flags t) 8256 134218760 := h.momentCut {0,1,6} {0} (1) (by decide +kernel)
include h in
private theorem c45 : Cut (flags t) 8658233960 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c46 : Cut (flags t) 8658234464 2216371687966 := reject hn (by decide +kernel)
include h in
private theorem c47 : Cut (flags t) 8658234472 0 := h.totalCut (by decide +kernel)
include h in
private theorem c48 : Cut (flags t) 8658234976 0 := h.totalCut (by decide +kernel)
include h in
private theorem c49 : Cut (flags t) 67122176 0 := h.momentCut {1,3,5,6} ∅ (1) (by decide +kernel)
include h in
private theorem c50 : Cut (flags t) 8591245312 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c51 : Cut (flags t) 8591507456 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c52 : Cut (flags t) 8724687464 0 := h.weightCut 0 (by decide +kernel)
include h in
private theorem c53 : Cut (flags t) 8256 1049092 := h.momentCut {0,1,6} {0} (1) (by decide +kernel)
include h in
private theorem c54 : Cut (flags t) 8757706752 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c55 : Cut (flags t) 8791261184 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c56 : Cut (flags t) 17180655616 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c57 : Cut (flags t) 17181442048 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c58 : Cut (flags t) 17280532480 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c59 : Cut (flags t) 17381195776 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c60 : Cut (flags t) 25769803776 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include h hn in
private theorem c61 : Cut (flags t) 8658234464 17348432414 := propagate (add 41 (c33 h) (add 0 (c46 hn) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c62 : Cut (flags t) 4192 0 := propagate (add 13 (c27 h) (add 0 (c35 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c63 : Cut (flags t) 0 8657043456 := propagate (add 41 (c33 h) (add 5 (c8 h) (add 12 (c11 h) (add 6 (c34 h st) (add 0 (c62 h st) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c64 : Cut (flags t) 17179873344 0 := propagate (add 41 (c33 h) (add 33 (c60 h) (add 26 (c63 h st) (add 27 (c59 h) (add 25 (c58 h) (add 4 (c25 h) (add 5 (c62 h st) (add 19 (c7 h) (add 20 (c57 h) (add 18 (c56 h) (add 13 (c16 h) (add 11 (c1 h) (add 0 (c26 h) (nil (flags t))))))))))))))) (by decide +kernel)
include h st in
private theorem c65 : Cut (flags t) 17179873280 0 := propagate (add 41 (c33 h) (add 33 (c60 h) (add 26 (c63 h st) (add 27 (c59 h) (add 6 (c64 h st) (add 13 (c12 h) (add 20 (c13 h) (add 5 (c34 h st) (add 19 (c30 h) (add 0 (c7 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c66 : Cut (flags t) 17179869184 0 := propagate (add 41 (c33 h) (add 33 (c60 h) (add 26 (c63 h st) (add 25 (c58 h) (add 27 (c59 h) (add 12 (c65 h st) (add 5 (c5 h) (add 19 (c10 h) (add 6 (c34 h st) (add 20 (c57 h) (add 18 (c56 h) (add 4 (c25 h) (add 13 (c16 h) (add 11 (c1 h) (add 0 (c26 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c67 : Cut (flags t) 96 8589938688 := propagate (add 34 (c66 h st) (add 41 (c33 h) (add 26 (c63 h st) (add 19 (c10 h) (add 27 (c29 h) (add 20 (c28 h) (add 0 (c19 h) (nil (flags t))))))))) (by decide +kernel)
include h st in
private theorem c68 : Cut (flags t) 8657043552 134218752 := propagate (add 41 (c33 h) (add 34 (c66 h st) (add 4 (c21 h) (add 20 (c19 h) (add 18 (c50 h) (add 25 (c24 h) (add 11 (c2 h) (add 19 (c28 h) (add 17 (c43 h) (add 13 (c18 h) (add 3 (c44 h) (add 9 (c45 h) (add 0 (c37 h st) (nil (flags t))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c69 : Cut (flags t) 96 134221824 := propagate (add 41 (c33 h) (add 34 (c66 h st) (add 33 (c67 h st) (add 4 (c21 h) (add 1 (c0 h) (add 13 (c18 h) (add 20 (c19 h) (add 19 (c28 h) (add 18 (c50 h) (add 26 (c9 h) (add 25 (c24 h) (add 17 (c43 h) (add 11 (c2 h) (add 10 (c68 h st) (add 3 (c47 h) (add 9 (c48 h) (add 2 (c39 h st) (add 0 (c61 h hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c70 : Cut (flags t) 134743104 101711872 := propagate (add 41 (c33 h) (add 34 (c66 h st) (add 13 (c17 h) (add 3 (c20 h) (add 2 (c39 h st) (add 9 (c41 h st) (add 0 (c53 h) (nil (flags t))))))))) (by decide +kernel)
include h st in
private theorem c71 : Cut (flags t) 64 1049088 := propagate (add 41 (c33 h) (add 34 (c66 h st) (add 13 (c17 h) (add 2 (c36 h st) (add 0 (c53 h) (nil (flags t))))))) (by decide +kernel)
include h st hn in
private theorem c72 : Cut (flags t) 96 4096 := propagate (add 34 (c66 h st) (add 41 (c33 h) (add 33 (c67 h st) (add 4 (c21 h) (add 27 (c69 h st hn) (add 25 (c54 h) (add 26 (c55 h) (add 19 (c9 h) (add 20 (c51 h) (add 18 (c23 h) (add 13 (c17 h) (add 11 (c2 h) (add 10 (c70 h st) (add 9 (c71 h st) (add 3 (c52 h) (add 2 (c39 h st) (add 0 (c40 h st) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c73 : Cut (flags t) 0 4128 := propagate (add 41 (c33 h) (add 34 (c66 h st) (add 33 (c5 h) (add 26 (c4 h) (add 19 (c3 h) (add 27 (c55 h) (add 20 (c51 h) (add 0 (c19 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c74 : Cut (flags t) 0 4096 := propagate (add 5 (c73 h st) (add 6 (c34 h st) (add 0 (c72 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c75 : Cut (flags t) 8589934592 1048576 := propagate (add 12 (c74 h st hn) (add 41 (c33 h) (add 34 (c66 h st) (add 11 (c22 h) (add 6 (c14 h) (add 27 (c19 h) (add 9 (c71 h st) (add 5 (c62 h st) (add 25 (c54 h) (add 26 (c55 h) (add 19 (c6 h) (add 18 (c23 h) (add 10 (c70 h st) (add 4 (c2 h) (add 2 (c38 h st) (add 3 (c42 h st) (add 0 (c40 h st) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c76 : Cut (flags t) 8657043456 0 := propagate (add 34 (c66 h st) (add 41 (c33 h) (add 12 (c74 h st hn) (add 20 (c75 h st hn) (add 18 (c50 h) (add 11 (c22 h) (add 25 (c24 h) (add 27 (c55 h) (add 4 (c2 h) (add 13 (c18 h) (add 6 (c15 h) (add 10 (c49 h) (add 3 (c44 h) (add 0 (c42 h st) (nil (flags t)))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c77 : Cut (flags t) 32 0 := propagate (add 12 (c74 h st hn) (add 6 (c34 h st) (add 0 (c62 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c78 : Cut (flags t) 8589934592 0 := propagate (add 5 (c77 h st hn) (add 41 (c33 h) (add 20 (c75 h st hn) (add 26 (c76 h st hn) (add 19 (c51 h) (add 0 (c6 h) (nil (flags t)))))))) (by decide +kernel)
include h st hn in
private theorem c79 : Cut (flags t) 0 67108864 := propagate (add 33 (c78 h st hn) (add 0 (c63 h st) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c80 : Cut (flags t) 0 524288 := propagate (add 33 (c78 h st hn) (add 5 (c77 h st hn) (add 41 (c33 h) (add 0 (c7 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c81 : Cut (flags t) 0 134217728 := propagate (add 34 (c66 h st) (add 41 (c33 h) (add 19 (c80 h st hn) (add 12 (c74 h st hn) (add 13 (c18 h) (add 20 (c19 h) (add 0 (c30 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c82 : Cut (flags t) 8192 0 := propagate (add 27 (c81 h st hn) (add 12 (c74 h st hn) (add 26 (c79 h st hn) (add 0 (c31 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c83 : Cut (flags t) 1048576 0 := propagate (add 27 (c81 h st hn) (add 26 (c79 h st hn) (add 19 (c80 h st hn) (add 0 (c32 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c84 : Cut (flags t) 0 0 := propagate (add 20 (c83 h st hn) (add 13 (c82 h st hn) (add 41 (c33 h) (add 34 (c66 h st) (add 0 (c17 h) (nil (flags t))))))) (by decide +kernel)
include h st in
theorem cover : Canon 7 t := by
  by_contra hn
  exact c84 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K7
