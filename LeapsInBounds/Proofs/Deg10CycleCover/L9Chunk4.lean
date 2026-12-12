module

public import LeapsInBounds.Proofs.Deg10CycleCover.L9Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10CycleCover.L9Chunk4

open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover
open LeapsInBounds.Proofs.Deg10CycleCover.L9Shared

set_option maxRecDepth 1000000

private def certs4 : List CycleCert := [
  .farkas [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -9, -9, 0, 0, 0, 8, 10, 10, -3, 6, 4, 4, 0, 0, 0, 6, 4, 4, 0, 0, 0, -5, -5, 0, 0, 0, -3, 2, 0, 0, 2, 0, 0, -1, -1, 1, 0, 0, 0],
  .farkas [-12, -12, -12, -12, -12, -12, 12, -12, -12, -37, 13, 12, 100, 0, 0, 0, 0, 0, 12, 100, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, -87, -87, 0, 0, 0, -37, 50, 50, 50, 25, 25, 50, -37, -12, -12, 0, 0],
  (.branch 0 ((.branch 1 (.farkas [-1, -1, -1, 2, -1, -1, -2, -1, -1, 1, -3, 1, 4, 4, 0, 0, 0, 0, 1, 4, 4, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1, -1, -1, 0, 0]) (.farkas [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 4, 4, 4, 2, 2, -5, -5, 1, 1, 4, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, -5, 2, 2, -3, 4, 4, 4, 4, -3, 0, 0]))) (.farkas [-18, -18, -18, -18, -18, -18, -18, -18, -18, -18, 0, -18, 91, 91, 27, 27, -100, -100, 18, 18, 91, 0, 0, 0, 0, 18, 91, 0, 0, 0, 0, 0, 0, 0, 0, 0, -82, -82, 9, 9, -55, 73, 73, 73, 73, -18, 0, 0])),
  (.branch 0 (.farkas [-1, -1, 3, 1, -1, -1, -1, -1, -1, 1, -3, -3, 0, 0, 0, 4, 4, 4, -3, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 0, 0, 0, 2, 2, 0, 1, -1, -1, 0]) (.farkas [-12, -12, -12, -75, -12, -12, 25, -12, -12, 12, -50, 0, 0, 0, 0, 100, 62, 13, 12, 13, 0, 0, 0, 50, 0, 25, 12, 0, 0, 50, 50, 0, -12, 0, 0, 0, 0, 12, 0, 0, -12, -25, 0, 0, 25, -12, 50]))
]

set_option maxHeartbeats 800000 in
theorem cover_ok :
    (((goValid 9 9).drop 773).take 193).all (fun d0 => degs.any (· == canonDeg 9 d0)) = true := by
  decide

set_option maxHeartbeats 1200000 in
private theorem certs_ok :
    (((degs.drop 83).take 4).zip certs4).all (fun p => checkCycleCert 9 p.1 true p.2) = true := by
  decide

theorem certified_chunk {d : List Nat} (hd : d ∈ ((degs.drop 83).take 4)) :
    ∃ cert : CycleCert, checkCycleCert 9 d true cert = true := by
  have hok := List.all_eq_true.mp certs_ok
  have hlen : ((degs.drop 83).take 4).length = certs4.length := by decide
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hd
  have hkc : k < certs4.length := hlen ▸ hk
  refine ⟨certs4[k], ?_⟩
  have hzip := hok ((((degs.drop 83).take 4).zip certs4)[k]'(by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hk, hkc⟩)) (List.getElem_mem _)
  rw [List.getElem_zip, hget] at hzip
  exact hzip

end LeapsInBounds.Proofs.Deg10CycleCover.L9Chunk4
