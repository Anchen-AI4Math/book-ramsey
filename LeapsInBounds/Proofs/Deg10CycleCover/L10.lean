module

public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk0
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk1
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk2
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk3
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk4
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk5
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk6
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk7
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk8
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk9
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk10
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk11
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk12
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk13
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk14
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk15
public import LeapsInBounds.Proofs.Deg10CycleCover.L10Chunk16

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10CycleCover.L10

open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover
open LeapsInBounds.Proofs.Deg10CycleCover.L10Shared

set_option maxRecDepth 1000000

private theorem goValid_len : (goValid 10 10).length = 2464 := by
  decide

private theorem degs_len : degs.length = 160 := by
  decide

private theorem degs_cover {d0 : List Nat} (hd0 : d0 ∈ goValid 10 10) :
    d0.all (fun _ => true) = true → degs.any (· == canonDeg 10 d0) = true := by
  intro _
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hd0
  have hkl : k < 2464 := goValid_len ▸ hk
  rw [← hget]
  by_cases h0 : k < 144
  · exact List.all_eq_true.mp L10Chunk0.cover_ok _
      (getElem_mem_slice (goValid 10 10) 0 144 k hk (by omega) (by omega))
  · by_cases h1 : k < 289
    · exact List.all_eq_true.mp L10Chunk1.cover_ok _
        (getElem_mem_slice (goValid 10 10) 144 145 k hk (by omega) (by omega))
    · by_cases h2 : k < 434
      · exact List.all_eq_true.mp L10Chunk2.cover_ok _
          (getElem_mem_slice (goValid 10 10) 289 145 k hk (by omega) (by omega))
      · by_cases h3 : k < 579
        · exact List.all_eq_true.mp L10Chunk3.cover_ok _
            (getElem_mem_slice (goValid 10 10) 434 145 k hk (by omega) (by omega))
        · by_cases h4 : k < 724
          · exact List.all_eq_true.mp L10Chunk4.cover_ok _
              (getElem_mem_slice (goValid 10 10) 579 145 k hk (by omega) (by omega))
          · by_cases h5 : k < 869
            · exact List.all_eq_true.mp L10Chunk5.cover_ok _
                (getElem_mem_slice (goValid 10 10) 724 145 k hk (by omega) (by omega))
            · by_cases h6 : k < 1014
              · exact List.all_eq_true.mp L10Chunk6.cover_ok _
                  (getElem_mem_slice (goValid 10 10) 869 145 k hk (by omega) (by omega))
              · by_cases h7 : k < 1159
                · exact List.all_eq_true.mp L10Chunk7.cover_ok _
                    (getElem_mem_slice (goValid 10 10) 1014 145 k hk (by omega) (by omega))
                · by_cases h8 : k < 1304
                  · exact List.all_eq_true.mp L10Chunk8.cover_ok _
                      (getElem_mem_slice (goValid 10 10) 1159 145 k hk (by omega) (by omega))
                  · by_cases h9 : k < 1449
                    · exact List.all_eq_true.mp L10Chunk9.cover_ok _
                        (getElem_mem_slice (goValid 10 10) 1304 145 k hk (by omega) (by omega))
                    · by_cases h10 : k < 1594
                      · exact List.all_eq_true.mp L10Chunk10.cover_ok _
                          (getElem_mem_slice (goValid 10 10) 1449 145 k hk (by omega) (by omega))
                      · by_cases h11 : k < 1739
                        · exact List.all_eq_true.mp L10Chunk11.cover_ok _
                            (getElem_mem_slice (goValid 10 10) 1594 145 k hk (by omega) (by omega))
                        · by_cases h12 : k < 1884
                          · exact List.all_eq_true.mp L10Chunk12.cover_ok _
                              (getElem_mem_slice (goValid 10 10) 1739 145 k hk (by omega) (by omega))
                          · by_cases h13 : k < 2029
                            · exact List.all_eq_true.mp L10Chunk13.cover_ok _
                                (getElem_mem_slice (goValid 10 10) 1884 145 k hk (by omega) (by omega))
                            · by_cases h14 : k < 2174
                              · exact List.all_eq_true.mp L10Chunk14.cover_ok _
                                  (getElem_mem_slice (goValid 10 10) 2029 145 k hk (by omega) (by omega))
                              · by_cases h15 : k < 2319
                                · exact List.all_eq_true.mp L10Chunk15.cover_ok _
                                    (getElem_mem_slice (goValid 10 10) 2174 145 k hk (by omega) (by omega))
                                · exact List.all_eq_true.mp L10Chunk16.cover_ok _
                                    (getElem_mem_slice (goValid 10 10) 2319 145 k hk (by omega) (by omega))

theorem all_certified {d : List Nat} (hd : d ∈ allValidCanonDegs 10) :
    ∃ cert : CycleCert, checkCycleCert 10 d false cert = true := by
  unfold allValidCanonDegs at hd
  rw [List.mem_eraseDups, List.mem_map] at hd
  obtain ⟨d0, hd0, hcanon⟩ := hd
  have hany := degs_cover hd0 (by simp)
  obtain ⟨a, ha, hbeq⟩ := List.any_eq_true.mp hany
  have hmem : d ∈ degs := by
    have heq : a = d := by simpa [beq_iff_eq, hcanon] using hbeq
    exact heq ▸ ha
  obtain ⟨m, hm, hgetm⟩ := List.mem_iff_getElem.mp hmem
  have hml : m < 160 := degs_len ▸ hm
  rw [← hgetm]
  by_cases hc0 : m < 12
  · exact L10Chunk0.certified_chunk
      (getElem_mem_slice degs 0 12 m hm (by omega) (by omega))
  · by_cases hc1 : m < 38
    · exact L10Chunk1.certified_chunk
        (getElem_mem_slice degs 12 26 m hm (by omega) (by omega))
    · by_cases hc2 : m < 52
      · exact L10Chunk2.certified_chunk
          (getElem_mem_slice degs 38 14 m hm (by omega) (by omega))
      · by_cases hc3 : m < 71
        · exact L10Chunk3.certified_chunk
            (getElem_mem_slice degs 52 19 m hm (by omega) (by omega))
        · by_cases hc4 : m < 79
          · exact L10Chunk4.certified_chunk
              (getElem_mem_slice degs 71 8 m hm (by omega) (by omega))
          · by_cases hc5 : m < 90
            · exact L10Chunk5.certified_chunk
                (getElem_mem_slice degs 79 11 m hm (by omega) (by omega))
            · by_cases hc6 : m < 97
              · exact L10Chunk6.certified_chunk
                  (getElem_mem_slice degs 90 7 m hm (by omega) (by omega))
              · by_cases hc7 : m < 104
                · exact L10Chunk7.certified_chunk
                    (getElem_mem_slice degs 97 7 m hm (by omega) (by omega))
                · by_cases hc8 : m < 113
                  · exact L10Chunk8.certified_chunk
                      (getElem_mem_slice degs 104 9 m hm (by omega) (by omega))
                  · by_cases hc9 : m < 118
                    · exact L10Chunk9.certified_chunk
                        (getElem_mem_slice degs 113 5 m hm (by omega) (by omega))
                    · by_cases hc10 : m < 119
                      · exact L10Chunk10.certified_chunk
                          (getElem_mem_slice degs 118 1 m hm (by omega) (by omega))
                      · by_cases hc11 : m < 133
                        · exact L10Chunk11.certified_chunk
                            (getElem_mem_slice degs 119 14 m hm (by omega) (by omega))
                        · by_cases hc12 : m < 138
                          · exact L10Chunk12.certified_chunk
                              (getElem_mem_slice degs 133 5 m hm (by omega) (by omega))
                          · by_cases hc13 : m < 143
                            · exact L10Chunk13.certified_chunk
                                (getElem_mem_slice degs 138 5 m hm (by omega) (by omega))
                            · by_cases hc14 : m < 144
                              · exact L10Chunk14.certified_chunk
                                  (getElem_mem_slice degs 143 1 m hm (by omega) (by omega))
                              · by_cases hc15 : m < 157
                                · exact L10Chunk15.certified_chunk
                                    (getElem_mem_slice degs 144 13 m hm (by omega) (by omega))
                                · exact L10Chunk16.certified_chunk
                                    (getElem_mem_slice degs 157 3 m hm (by omega) (by omega))

#print axioms all_certified

end LeapsInBounds.Proofs.Deg10CycleCover.L10
