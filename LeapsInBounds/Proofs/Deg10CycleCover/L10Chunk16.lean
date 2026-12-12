module

public import LeapsInBounds.Proofs.Deg10CycleCover.L10Shared

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk16

open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover
open LeapsInBounds.Proofs.Deg10CycleCover.L10Shared

set_option maxRecDepth 1000000

private def certs16 : List CycleCert := [
  .farkas [-238, -238, -238, -238, -238, -238, -238, -238, -238, -238, -238, 95, 95, 95, 48, 857, 857, 905, -762, -714, 95, 143, 95, 48, 0, 0, 48, 95, 190, 143, 95, 0, 0, 0, 48, 95, 95, 48, 0, 0, 0, 95, 95, 48, 0, 0, -714, -762, 905, 857, -714, 952, 905, 1000, 952, -714, 0, 0],
  .farkas [-1, -1, -2, -1, -1, -1, 3, -1, -1, -1, -1, 6, 6, 10, 0, 0, 0, 0, -5, -5, 2, 6, 0, 0, 0, 0, 0, 0, 5, -1, 0, 0, 0, 0, 0, -5, -4, 0, 0, 0, 0, 2, 6, 0, 0, 0, 1, -5, 0, 0, -5, 0, 0, 6, 6, 1, 0],
  .farkas [-176, -1000, -176, -176, 118, -176, -176, -588, -176, -176, -176, 529, 353, 294, 0, 0, 294, 588, 471, 353, -294, -353, 294, 0, 0, 0, 294, 471, -176, 471, 294, 0, 0, 0, 294, 235, 59, 294, 0, 0, 0, -294, -59, 294, 0, 0, -176, 471, 588, 294, 353, 765, 588, 0, -176, -588]
]

set_option maxHeartbeats 800000 in
theorem cover_ok :
    (((goValid 10 10).drop 2319).take 145).all (fun d0 => degs.any (· == canonDeg 10 d0)) = true := by
  decide

set_option maxHeartbeats 1200000 in
private theorem certs_ok :
    (((degs.drop 157).take 3).zip certs16).all (fun p => checkCycleCert 10 p.1 false p.2) = true := by
  decide

theorem certified_chunk {d : List Nat} (hd : d ∈ ((degs.drop 157).take 3)) :
    ∃ cert : CycleCert, checkCycleCert 10 d false cert = true := by
  have hok := List.all_eq_true.mp certs_ok
  have hlen : ((degs.drop 157).take 3).length = certs16.length := by decide
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hd
  have hkc : k < certs16.length := hlen ▸ hk
  refine ⟨certs16[k], ?_⟩
  have hzip := hok ((((degs.drop 157).take 3).zip certs16)[k]'(by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hk, hkc⟩)) (List.getElem_mem _)
  rw [List.getElem_zip, hget] at hzip
  exact hzip

end LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk16
