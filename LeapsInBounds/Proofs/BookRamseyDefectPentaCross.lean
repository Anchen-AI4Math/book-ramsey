module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaCore
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {r d : Mat} (h : Laws r d) {i j k : I} {x y z : V}

theorem apart : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j,
    x ≠ y ∧ bitCountN 5 (mask x &&& mask y) = 0 := by decide +kernel
theorem noT (hx : x ∈ S i) : x ∉ T := Finset.disjoint_left.mp (dST i) hx

include h
theorem pos_ct {s : Finset V} (hi : 0 < ct r x s) : ∃ y ∈ s, r x y = 1 := by
  rw [ct_card h] at hi
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (s.filter fun a => r x a = 1).card by omega)
  exact ⟨y,(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩

theorem dot_le (ne : x ≠ y) (s : Finset V)
    (hh : ∀ z ∈ s, r x z = 1 ∧ r y z = 1) :
    (s.card : ℤ) + 2*r x y + bitCountN 5 (mask x &&& mask y) ≤ 4 := by
  have hs : (s.card : ℤ) ≤ dot r x y := by
    calc
      _ = ∑ _z ∈ s, (1 : ℤ) := by simp
      _ = ∑ z ∈ s, r x z * r y z := Finset.sum_congr rfl (fun z m => by
        rw [(hh z m).1, (hh z m).2, one_mul])
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => mul_nonneg (by rcases h.bit x z with e|e <;> omega)
          (by rcases h.bit y z with e|e <;> omega))
  have hd := h.cap x y ne
  have hn := h.nn x y
  omega

variable {c : I → V} (a : Centers r c)
include a

theorem excl (hx : x ∈ S i) (ne : x ≠ c i) (hz : z ∉ T)
    (hit : r (c i) z = 1) : r x z = 0 := by
  have u := leaves h a hx ne
  have p : 0 < ct r x (O i) := by
    rw [outside_count h hx,ct_card h]
    have w : c i ∈ (S i).filter (fun b => r x b = 1) :=
      Finset.mem_filter.mpr ⟨a.mem i, (h.sym _ _).trans u⟩
    exact_mod_cast Finset.card_pos.mpr ⟨_,w⟩
  obtain ⟨w,hw,hwx⟩ := pos_ct h p
  have wz : w ≠ z := fun e => hz (e ▸ (Finset.mem_sdiff.mp hw).1)
  rcases h.bit x z with e|e
  · exact e
  have le := dot_le h ne.symm {w,z} (by
    intro y m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact ⟨hitsO h a hw,hwx⟩
    · rw [Finset.mem_singleton.mp m]; exact ⟨hit,e⟩)
  rw [u,capS _ _ (a.mem i) _ hx] at le
  simp [wz] at le

theorem just (hz : z ∉ T) (hit : r (c i) z = 1) : ct r z (S i) = 1 := by
  unfold ct
  rw [Finset.sum_eq_single_of_mem (c i) (a.mem i)
    (fun x hx ne => (h.sym z x).trans (excl h a hx ne hz hit)),h.sym,hit]

theorem far_edge (f : far i j = true) : r (c i) (c j) = 1 := by
  have ij : i ≠ j := by rintro rfl; simp [far_self] at f
  rcases h.bit (c i) (c j) with e|e
  · obtain ⟨y,hy,hy1⟩ := pos_ct h (show 0 < ct r (c i) (S j) by rw [one h a ij]; decide)
    have ny : y ≠ c j := fun he => by rw [he,e] at hy1; contradiction
    have bound (u : V) (hu : u ∈ S i) : ct r u (S j) ≤ 1 := by
      by_cases p : u = c i
      · rw [p,one h a ij]
      rcases h.bit (c j) u with b|b
      · have sub : ((S j).filter (fun w => r u w = 1)) ⊆ ((S j).erase (c j)).erase y := by
          intro w hw
          obtain ⟨m,z⟩ := Finset.mem_filter.mp hw
          have eq : r u y = 0 := excl h a hu p (noT hy) hy1
          exact Finset.mem_erase.mpr ⟨by rintro rfl; omega,
            Finset.mem_erase.mpr ⟨by rintro rfl; rw [h.sym,b] at z; contradiction,m⟩⟩
        have lc := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ny,hy⟩),
          Finset.card_erase_of_mem (a.mem j),cs] at lc
        rw [ct_card h]; omega
      · rw [just h a (noT hu) b]
    have le := Finset.sum_le_sum bound
    rw [h.cross,if_pos (Or.inr f),Finset.sum_const,cs] at le
    norm_num at le
  · exact e
#print axioms far_edge

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
