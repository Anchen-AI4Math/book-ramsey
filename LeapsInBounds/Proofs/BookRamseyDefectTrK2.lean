module
public import LeapsInBounds.Proofs.BookRamseyDefectTrTable
public import LeapsInBounds.Proofs.BookRamseyDefectTrLex
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K2
open LeapsInBounds.Proofs.IncidenceCuts
open Model
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {t : Block} (h : Limited 2 t) (st : Stable 2 t) (hn : ¬ Canon 2 t)
include h in
private theorem c0 : Cut (flags t) 0 100795400 := h.rowCut 3 (by decide +kernel)
include h in
private theorem c1 : Cut (flags t) 0 167904264 := h.rowCut 3 (by decide +kernel)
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
private theorem c13 : Cut (flags t) 0 2199158530048 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c14 : Cut (flags t) 0 2216204181504 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c15 : Cut (flags t) 0 2216337350656 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c16 : Cut (flags t) 0 2216338391040 := h.rowCut 6 (by decide +kernel)
include h in
private theorem c17 : Cut (flags t) 1057346 0 := h.pairCut 1 6 (by decide +kernel)
include h in
private theorem c18 : Cut (flags t) 1057348 0 := h.pairCut 2 6 (by decide +kernel)
include h in
private theorem c19 : Cut (flags t) 67108904 0 := h.pairCut 3 5 (by decide +kernel)
include h in
private theorem c20 : Cut (flags t) 67764224 0 := h.pairCut 3 5 (by decide +kernel)
include h in
private theorem c21 : Cut (flags t) 8690597888 0 := h.pairCut 3 5 (by decide +kernel)
include h in
private theorem c22 : Cut (flags t) 134217800 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c23 : Cut (flags t) 134226944 0 := h.pairCut 3 6 (by decide +kernel)
include h in
private theorem c24 : Cut (flags t) 8589934640 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c25 : Cut (flags t) 8590721024 0 := h.pairCut 4 5 (by decide +kernel)
include h in
private theorem c26 : Cut (flags t) 12384 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c27 : Cut (flags t) 1572960 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c28 : Cut (flags t) 1585152 0 := h.pairCut 5 6 (by decide +kernel)
include h in
private theorem c29 : Cut (flags t) 2199023255552 0 := h.pairCut 5 6 (by decide +kernel)
include h st in
private theorem c30 : Cut (flags t) 32 64 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c31 : Cut (flags t) 4192 8192 := symCut h.toModel st (![0,1,2,3,4,6,5]) (![0,1,2]) (by decide +kernel)
include h st in
private theorem c32 : Cut (flags t) 2 4 := symCut h.toModel st (![0,2,1,4,3,5,6]) (![1,0,2]) (by decide +kernel)
include h in
private theorem c33 : Cut (flags t) 67118080 0 := h.momentCut {1,3,5,6} {0} (1) (by decide +kernel)
include h in
private theorem c34 : Cut (flags t) 67121152 0 := h.momentCut {1,3,5,6} {0} (1) (by decide +kernel)
include hn in
private theorem c35 : Cut (flags t) 8658233440 2216371688990 := reject hn (by decide +kernel)
include hn in
private theorem c36 : Cut (flags t) 8658233444 2216371688986 := reject hn (by decide +kernel)
include h in
private theorem c37 : Cut (flags t) 8658233446 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c38 : Cut (flags t) 8658233952 2216371688478 := reject hn (by decide +kernel)
include h in
private theorem c39 : Cut (flags t) 8591245312 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c40 : Cut (flags t) 8591507456 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include hn in
private theorem c41 : Cut (flags t) 8724818016 2216305104414 := reject hn (by decide +kernel)
include h in
private theorem c42 : Cut (flags t) 524324 4610 := h.momentCut {0,2,5} {1} (1) (by decide +kernel)
include h in
private theorem c43 : Cut (flags t) 8724818022 0 := h.totalCut (by decide +kernel)
include hn in
private theorem c44 : Cut (flags t) 8724818528 2216305103902 := reject hn (by decide +kernel)
include h in
private theorem c45 : Cut (flags t) 8724818532 0 := h.totalCut (by decide +kernel)
include h in
private theorem c46 : Cut (flags t) 134230016 0 := h.momentCut {1,3,5,6} {0} (1) (by decide +kernel)
include h in
private theorem c47 : Cut (flags t) 8757706752 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c48 : Cut (flags t) 201326592 0 := h.momentCut {3,5,6} {0,2} (1) (by decide +kernel)
include h in
private theorem c49 : Cut (flags t) 17181442048 0 := h.momentCut {2,4,5,6} {1} (1) (by decide +kernel)
include h in
private theorem c50 : Cut (flags t) 17280532480 0 := h.momentCut {3,4,5,6} {2} (1) (by decide +kernel)
include h in
private theorem c51 : Cut (flags t) 25769803776 0 := h.momentCut {4,5,6} {1,2} (1) (by decide +kernel)
include h hn in
private theorem c52 : Cut (flags t) 8658233440 17348433438 := propagate (add 41 (c29 h) (add 0 (c35 hn) (nil (flags t)))) (by decide +kernel)
include h hn in
private theorem c53 : Cut (flags t) 8658233444 17348433434 := propagate (add 41 (c29 h) (add 0 (c36 hn) (nil (flags t)))) (by decide +kernel)
include h hn in
private theorem c54 : Cut (flags t) 8658233952 17348432926 := propagate (add 41 (c29 h) (add 0 (c38 hn) (nil (flags t)))) (by decide +kernel)
include h hn in
private theorem c55 : Cut (flags t) 8724818016 17281848862 := propagate (add 41 (c29 h) (add 0 (c41 hn) (nil (flags t)))) (by decide +kernel)
include h hn in
private theorem c56 : Cut (flags t) 8724818528 17281848350 := propagate (add 41 (c29 h) (add 0 (c44 hn) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c57 : Cut (flags t) 4192 0 := propagate (add 13 (c26 h) (add 0 (c31 h st) (nil (flags t)))) (by decide +kernel)
include h st in
private theorem c58 : Cut (flags t) 0 8657043456 := propagate (add 41 (c29 h) (add 5 (c8 h) (add 12 (c11 h) (add 6 (c30 h st) (add 0 (c57 h st) (nil (flags t))))))) (by decide +kernel)
include h st in
private theorem c59 : Cut (flags t) 17179873280 0 := propagate (add 41 (c29 h) (add 33 (c51 h) (add 26 (c58 h st) (add 27 (c48 h) (add 13 (c34 h) (add 6 (c12 h) (add 20 (c13 h) (add 5 (c57 h st) (add 19 (c49 h) (add 0 (c7 h) (nil (flags t)))))))))))) (by decide +kernel)
include h st in
private theorem c60 : Cut (flags t) 17179869184 0 := propagate (add 41 (c29 h) (add 33 (c51 h) (add 26 (c58 h st) (add 27 (c48 h) (add 25 (c50 h) (add 12 (c59 h st) (add 5 (c5 h) (add 19 (c10 h) (add 6 (c30 h st) (add 3 (c19 h) (add 20 (c27 h) (add 17 (c20 h) (add 13 (c13 h) (add 10 (c1 h) (add 0 (c33 h) (nil (flags t))))))))))))))))) (by decide +kernel)
include h st in
private theorem c61 : Cut (flags t) 96 8589938688 := propagate (add 34 (c60 h st) (add 41 (c29 h) (add 26 (c58 h st) (add 19 (c10 h) (add 27 (c48 h) (add 20 (c27 h) (add 0 (c16 h) (nil (flags t))))))))) (by decide +kernel)
include h st hn in
private theorem c62 : Cut (flags t) 67109472 4096 := propagate (add 41 (c29 h) (add 34 (c60 h st) (add 33 (c61 h st) (add 4 (c24 h) (add 25 (c21 h) (add 27 (c48 h) (add 20 (c16 h) (add 18 (c39 h) (add 11 (c2 h) (add 3 (c19 h) (add 13 (c15 h) (add 10 (c33 h) (add 17 (c1 h) (add 19 (c40 h) (add 1 (c17 h) (add 2 (c18 h) (add 0 (c54 h hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c63 : Cut (flags t) 67108960 4100 := propagate (add 41 (c29 h) (add 34 (c60 h st) (add 9 (c62 h st hn) (add 33 (c61 h st) (add 4 (c24 h) (add 25 (c21 h) (add 27 (c48 h) (add 20 (c16 h) (add 18 (c39 h) (add 11 (c2 h) (add 3 (c19 h) (add 13 (c15 h) (add 10 (c33 h) (add 17 (c1 h) (add 19 (c40 h) (add 1 (c32 h st) (add 0 (c52 h hn) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c64 : Cut (flags t) 67108960 4096 := propagate (add 41 (c29 h) (add 34 (c60 h st) (add 33 (c61 h st) (add 4 (c24 h) (add 25 (c21 h) (add 27 (c48 h) (add 3 (c19 h) (add 13 (c15 h) (add 20 (c16 h) (add 10 (c33 h) (add 19 (c40 h) (add 18 (c39 h) (add 17 (c1 h) (add 11 (c2 h) (add 9 (c62 h st hn) (add 2 (c63 h st hn) (add 1 (c37 h) (add 0 (c53 h hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c65 : Cut (flags t) 100 4608 := propagate (add 34 (c60 h st) (add 41 (c29 h) (add 33 (c61 h st) (add 4 (c24 h) (add 26 (c64 h st hn) (add 19 (c9 h) (add 18 (c25 h) (add 20 (c27 h) (add 27 (c16 h) (add 25 (c47 h) (add 11 (c2 h) (add 3 (c22 h) (add 13 (c14 h) (add 10 (c23 h) (add 17 (c0 h) (add 1 (c43 h) (add 0 (c42 h) (nil (flags t))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c66 : Cut (flags t) 96 4608 := propagate (add 41 (c29 h) (add 34 (c60 h st) (add 33 (c61 h st) (add 4 (c24 h) (add 26 (c64 h st hn) (add 19 (c9 h) (add 18 (c25 h) (add 20 (c27 h) (add 27 (c16 h) (add 25 (c47 h) (add 11 (c2 h) (add 3 (c22 h) (add 13 (c14 h) (add 10 (c23 h) (add 17 (c0 h) (add 2 (c65 h st hn) (add 1 (c32 h st) (add 0 (c55 h hn) (nil (flags t)))))))))))))))))))) (by decide +kernel)
include h st hn in
private theorem c67 : Cut (flags t) 96 4096 := propagate (add 34 (c60 h st) (add 41 (c29 h) (add 33 (c61 h st) (add 4 (c24 h) (add 26 (c64 h st hn) (add 19 (c9 h) (add 20 (c27 h) (add 18 (c25 h) (add 13 (c14 h) (add 27 (c16 h) (add 10 (c23 h) (add 25 (c47 h) (add 3 (c22 h) (add 17 (c0 h) (add 11 (c2 h) (add 9 (c66 h st hn) (add 2 (c45 h) (add 1 (c32 h st) (add 0 (c56 h hn) (nil (flags t))))))))))))))))))))) (by decide +kernel)
include h st in
private theorem c68 : Cut (flags t) 0 4128 := propagate (add 41 (c29 h) (add 34 (c60 h st) (add 33 (c5 h) (add 26 (c4 h) (add 19 (c3 h) (add 27 (c48 h) (add 20 (c40 h) (add 0 (c16 h) (nil (flags t)))))))))) (by decide +kernel)
include h st hn in
private theorem c69 : Cut (flags t) 0 4096 := propagate (add 5 (c68 h st) (add 6 (c30 h st) (add 0 (c67 h st hn) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c70 : Cut (flags t) 32 0 := propagate (add 12 (c69 h st hn) (add 6 (c30 h st) (add 0 (c57 h st) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c71 : Cut (flags t) 0 134217728 := propagate (add 34 (c60 h st) (add 12 (c69 h st hn) (add 5 (c70 h st hn) (add 41 (c29 h) (add 13 (c15 h) (add 20 (c16 h) (add 26 (c34 h) (add 19 (c28 h) (add 0 (c6 h) (nil (flags t))))))))))) (by decide +kernel)
include h st hn in
private theorem c72 : Cut (flags t) 67108864 0 := propagate (add 27 (c71 h st hn) (add 0 (c48 h) (nil (flags t)))) (by decide +kernel)
include h st hn in
private theorem c73 : Cut (flags t) 8192 0 := propagate (add 27 (c71 h st hn) (add 12 (c69 h st hn) (add 0 (c46 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c74 : Cut (flags t) 0 524288 := propagate (add 26 (c72 h st hn) (add 41 (c29 h) (add 5 (c70 h st hn) (add 0 (c6 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c75 : Cut (flags t) 0 1048576 := propagate (add 13 (c73 h st hn) (add 41 (c29 h) (add 34 (c60 h st) (add 0 (c14 h) (nil (flags t)))))) (by decide +kernel)
include h st hn in
private theorem c76 : Cut (flags t) 8589934592 0 := propagate (add 19 (c74 h st hn) (add 20 (c75 h st hn) (add 0 (c40 h) (nil (flags t))))) (by decide +kernel)
include h st hn in
private theorem c77 : Cut (flags t) 0 0 := propagate (add 26 (c72 h st hn) (add 33 (c76 h st hn) (add 0 (c58 h st) (nil (flags t))))) (by decide +kernel)
include h st in
theorem cover : Canon 2 t := by
  by_contra hn
  exact c77 (t := t) h st hn (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Orbit.K2
