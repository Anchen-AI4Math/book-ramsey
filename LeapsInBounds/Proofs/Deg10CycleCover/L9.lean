module

public import LeapsInBounds.Proofs.Deg10CycleCover.L9Chunk0
public import LeapsInBounds.Proofs.Deg10CycleCover.L9Chunk1
public import LeapsInBounds.Proofs.Deg10CycleCover.L9Chunk2
public import LeapsInBounds.Proofs.Deg10CycleCover.L9Chunk3
public import LeapsInBounds.Proofs.Deg10CycleCover.L9Chunk4
public import LeapsInBounds.Proofs.Deg10CycleCover.L9Chunk5

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10CycleCover.L9

open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover
open LeapsInBounds.Proofs.Deg10CycleCover.L9Shared

set_option maxRecDepth 1000000

private theorem goValid_len : (goValid 9 9).length = 1160 := by
  decide

private theorem degs_len : degs.length = 88 := by
  decide

private theorem degs_cover {d0 : List Nat} (hd0 : d0 ∈ goValid 9 9) :
    d0.all (fun _ => true) = true → degs.any (· == canonDeg 9 d0) = true := by
  intro _
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hd0
  have hkl : k < 1160 := goValid_len ▸ hk
  rw [← hget]
  by_cases h0 : k < 193
  · exact List.all_eq_true.mp L9Chunk0.cover_ok _
      (getElem_mem_slice (goValid 9 9) 0 193 k hk (by omega) (by omega))
  · by_cases h1 : k < 386
    · exact List.all_eq_true.mp L9Chunk1.cover_ok _
        (getElem_mem_slice (goValid 9 9) 193 193 k hk (by omega) (by omega))
    · by_cases h2 : k < 580
      · exact List.all_eq_true.mp L9Chunk2.cover_ok _
          (getElem_mem_slice (goValid 9 9) 386 194 k hk (by omega) (by omega))
      · by_cases h3 : k < 773
        · exact List.all_eq_true.mp L9Chunk3.cover_ok _
            (getElem_mem_slice (goValid 9 9) 580 193 k hk (by omega) (by omega))
        · by_cases h4 : k < 966
          · exact List.all_eq_true.mp L9Chunk4.cover_ok _
              (getElem_mem_slice (goValid 9 9) 773 193 k hk (by omega) (by omega))
          · exact List.all_eq_true.mp L9Chunk5.cover_ok _
              (getElem_mem_slice (goValid 9 9) 966 194 k hk (by omega) (by omega))

theorem all_certified {d : List Nat} (hd : d ∈ allValidCanonDegs 9) :
    ∃ cert : CycleCert, checkCycleCert 9 d true cert = true := by
  unfold allValidCanonDegs at hd
  rw [List.mem_eraseDups, List.mem_map] at hd
  obtain ⟨d0, hd0, hcanon⟩ := hd
  have hany := degs_cover hd0 (by simp)
  obtain ⟨a, ha, hbeq⟩ := List.any_eq_true.mp hany
  have hmem : d ∈ degs := by
    have heq : a = d := by simpa [beq_iff_eq, hcanon] using hbeq
    exact heq ▸ ha
  obtain ⟨m, hm, hgetm⟩ := List.mem_iff_getElem.mp hmem
  have hml : m < 88 := degs_len ▸ hm
  rw [← hgetm]
  by_cases hc0 : m < 24
  · exact L9Chunk0.certified_chunk
      (getElem_mem_slice degs 0 24 m hm (by omega) (by omega))
  · by_cases hc1 : m < 42
    · exact L9Chunk1.certified_chunk
        (getElem_mem_slice degs 24 18 m hm (by omega) (by omega))
    · by_cases hc2 : m < 62
      · exact L9Chunk2.certified_chunk
          (getElem_mem_slice degs 42 20 m hm (by omega) (by omega))
      · by_cases hc3 : m < 83
        · exact L9Chunk3.certified_chunk
            (getElem_mem_slice degs 62 21 m hm (by omega) (by omega))
        · by_cases hc4 : m < 87
          · exact L9Chunk4.certified_chunk
              (getElem_mem_slice degs 83 4 m hm (by omega) (by omega))
          · exact L9Chunk5.certified_chunk
              (getElem_mem_slice degs 87 1 m hm (by omega) (by omega))

#print axioms all_certified

end LeapsInBounds.Proofs.Deg10CycleCover.L9
