module

public import LeapsInBounds.Proofs.Deg10CycleCover.L10Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk9

open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover
open LeapsInBounds.Proofs.Deg10CycleCover.L10Shared

set_option maxRecDepth 1000000

private def certs9 : List CycleCert := [
  (.branch 2 (.farkas [-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 0, 0, 0, 5, 0, 8, 3, -2, -4, 0, 2, 2, 0, 0, 0, 2, 2, -4, -2, 3, 8, 0, 5, 0, 2, 6, 3, 0, 0, 0, 1, -2, 0, 5, 0, -4, 1, 0, 0, -4, -2, 3, 1, 6, 2, 0, 2, 0, 0, 0, 0]) (.farkas [-12, -12, -12, -12, -12, -12, -12, -12, -12, -12, -12, 0, 0, 13, 100, 0, 0, 0, -12, -88, 0, 12, 12, 0, 12, 0, 0, 0, -75, -12, 0, 100, 0, 88, 0, -50, 50, 38, 0, 0, 0, -37, -12, 0, 87, 0, -38, 0, 0, 0, -88, -12, 0, 13, 100, 12, 0, 12, 0, 0, 0, 0])),
  .farkas [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 4, 0, 0, 0, 0, 0, -1, -1, 4, 4, 0, 0, 0, 4, 4, 4, 0, 0, 0, 1, -1, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 3, 0, 0],
  .farkas [-15789, -15789, -15789, -15789, -15789, -15789, -15789, -15789, -15789, -15789, -15789, 0, 0, 26316, 63158, 0, 0, 0, 26316, 26316, 0, 26316, 63158, 0, 0, 0, 26316, 26316, -10526, -15789, 26316, 26316, 0, 26316, 36842, -10526, 26316, 26316, 0, 0, 0, -10526, -10526, 0, 0, 0, -10526, 26316, 0, 0, 26316, 0, 0, -10526, -10526, -10526, 10526, 100000, 0, 0, 0],
  (.branch 207 (.farkas [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, 4, 4, 0, 0, 0, -1, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, -1, 0, 0, 0, 1, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 3, 4, 0, 0, 0]) (.farkas [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, 4, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 5, 0, 1, -1, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0])),
  (.branch 0 (.farkas [-25, -25, -25, -25, -25, -25, -25, -25, -25, -25, -25, 0, 0, 75, 42, 0, 0, 0, 25, 8, 0, 58, 83, 0, 0, 0, 42, 25, 0, -25, 42, 42, 0, 42, 42, 8, 25, 42, 0, 0, 0, 0, 17, 0, 0, 0, 0, 25, 0, 0, 8, -17, 0, 0, 17, 0, 17, 100, 58, 17]) (.farkas [-11, -11, -11, -11, -11, -11, -11, -11, -11, -11, -11, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 100, 0, 0, 0, 11, 11, -33, -11, 44, 44, 0, 0, 0, 67, 44, 44, 0, 0, 0, -56, -56, 0, 0, 0, -33, 22, 0, 0, 22, 0, 0, -11, -11, 11, 0, 0, 0, 0]))
]

set_option maxHeartbeats 800000 in
theorem cover_ok :
    (((goValid 10 10).drop 1304).take 145).all (fun d0 => degs.any (· == canonDeg 10 d0)) = true := by
  decide

set_option maxHeartbeats 1200000 in
private theorem certs_ok :
    (((degs.drop 113).take 5).zip certs9).all (fun p => checkCycleCert 10 p.1 false p.2) = true := by
  decide

theorem certified_chunk {d : List Nat} (hd : d ∈ ((degs.drop 113).take 5)) :
    ∃ cert : CycleCert, checkCycleCert 10 d false cert = true := by
  have hok := List.all_eq_true.mp certs_ok
  have hlen : ((degs.drop 113).take 5).length = certs9.length := by decide
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hd
  have hkc : k < certs9.length := hlen ▸ hk
  refine ⟨certs9[k], ?_⟩
  have hzip := hok ((((degs.drop 113).take 5).zip certs9)[k]'(by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hk, hkc⟩)) (List.getElem_mem _)
  rw [List.getElem_zip, hget] at hzip
  exact hzip

end LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk9
