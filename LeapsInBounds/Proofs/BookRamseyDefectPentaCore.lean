module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaData
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {r d : Mat} (h : Laws r d) {i j k : I} {x y z : V}

theorem cs : ∀ i, (S i).card = 3 := by decide +kernel
theorem co : ∀ i, (O i).card = 2 := by decide +kernel
theorem far_self : ∀ i, far i i = false := by decide +kernel
theorem cspec : ∀ i, col i = S i ∪ (T ∩ col i) := by decide +kernel
theorem dST : ∀ i, Disjoint (S i) T := by decide +kernel
theorem meet : ∀ i j, i ≠ j → ((O i ∩ col j).card : ℤ) =
    (if far i j then 2 else 1) := by decide +kernel
theorem capS : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, bitCountN 5 (mask x &&& mask y) = 1 := by
  decide +kernel

include h
theorem ct_card (r₀ : Finset V) (u : V) :
    ct r u r₀ = ((r₀.filter fun a => r u a = 1).card : ℤ) := by
  exact BookRamseyOneLow112.sum_filter_one_eq_card _ _ (fun w _ => h.bit _ w)

theorem all_of_ct {s : Finset V} (he : ct r x s = s.card) :
    ∀ y ∈ s, r x y = 1 := by
  rw [ct_card h] at he
  have sub := Finset.filter_subset (fun a => r x a = 1) s
  have e := Finset.eq_of_subset_of_card_le sub (by omega)
  intro y hy
  exact (Finset.mem_filter.mp (e.symm ▸ hy : y ∈ s.filter (fun a => r x a = 1))).2

theorem center_exists (i : I) : ∃ x ∈ S i, ct r x (S i) = 2 := by
  by_contra! he
  have bound : ∀ x ∈ S i, ct r x (S i) ≤ 1 := by
    intro x hx
    have sub : ((S i).filter (fun a => r x a = 1)) ⊆ (S i).erase x := by
      intro y m
      obtain ⟨a,b⟩ := Finset.mem_filter.mp m
      exact Finset.mem_erase.mpr ⟨by rintro rfl; simp [h.loop] at b,a⟩
    have hd := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem hx, cs] at hd
    have bad := he x hx
    rw [ct_card h] at bad ⊢
    omega
  have le := Finset.sum_le_sum bound
  rw [h.cross,if_pos (Or.inl rfl),Finset.sum_const,cs] at le
  norm_num at le

structure Centers (r : Mat) (c : I → V) : Prop where
  mem : ∀ i, c i ∈ S i
  deg : ∀ i, ct r (c i) (S i) = 2

variable {c : I → V} (a : Centers r c)
include a

theorem leaves (hx : x ∈ S i) (ne : x ≠ c i) : r (c i) x = 1 := by
  apply all_of_ct h (s := (S i).erase (c i)) _ x (Finset.mem_erase.mpr ⟨ne,hx⟩)
  have e := Finset.sum_erase_add _ (fun w => r (c i) w) (a.mem i)
  rw [h.loop,add_zero] at e
  unfold ct
  rw [e,Finset.card_erase_of_mem (a.mem i), cs]
  exact a.deg i

omit a in
theorem outside_count (hx : x ∈ S i) : ct r x (O i) = ct r x (S i) := by
  have m := h.mix i x hx i
  have f := h.tr i x hx
  rw [far_self, if_neg (by decide : ¬ false = true)] at m
  have ht : T = O i ∪ (T ∩ col i) := by ext; simp [O]; tauto
  have ds : Disjoint (S i) (T ∩ col i) := (dST i).mono_right Finset.inter_subset_left
  have dt : Disjoint (O i) (T ∩ col i) := by
    exact Finset.disjoint_left.mpr fun w hw hm => (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp hm).2
  unfold ct at *
  rw [cspec, Finset.sum_union ds] at m
  rw [ht, Finset.sum_union dt] at f
  omega

theorem hitsO (hx : x ∈ O i) : r (c i) x = 1 := by
  exact all_of_ct h (by rw [outside_count h (a.mem i),a.deg,co]; rfl) x hx

theorem hitsT (hx : x ∈ T) : r (c i) x = if x ∈ O i then 1 else 0 := by
  split
  · exact hitsO h a ‹_›
  · rename_i no
    have s : insert x (O i) ⊆ T := Finset.insert_subset hx Finset.sdiff_subset
    have le := Finset.sum_le_sum_of_subset_of_nonneg s
      (f := fun w => r (c i) w) (fun w _ _ => by rcases h.bit (c i) w with e|e <;> omega)
    rw [Finset.sum_insert no] at le
    change r (c i) x + ct r (c i) (O i) ≤ ct r (c i) T at le
    rw [h.tr i _ (a.mem i),outside_count h (a.mem i),a.deg] at le
    rcases h.bit (c i) x with e|e <;> omega

theorem one (ne : i ≠ j) : ct r (c i) (S j) = 1 := by
  have m := h.mix i _ (a.mem i) j
  have ds : Disjoint (S j) (T ∩ col j) := (dST j).mono_right Finset.inter_subset_left
  have e : ct r (c i) (T ∩ col j) = ((O i ∩ col j).card : ℤ) := by
    rw [ct_card h]
    congr 2
    ext w
    simp only [Finset.mem_filter,Finset.mem_inter]
    by_cases ht : w ∈ T
    · by_cases he : w ∈ O i <;> simp [hitsT h a (i := i) ht,ht,he]
    · simp [ht,O]
  unfold ct at *
  rw [cspec,Finset.sum_union ds,e,meet i j ne] at m
  split at m <;> omega

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
