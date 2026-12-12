module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaBudget
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {r d : Mat} (h : Laws r d) {i j k : I} {x y z : V}

theorem sharedBit : ∀ i, ∀ u ∈ S i, bitCountN 5 (mask u &&& mask (t i)) = 1 := by
  decide +kernel

variable {c : I → V} (a : Centers r c)
include h a

theorem forbid (f : far i j = false) (m : x ∈ S j) (e : r (c i) x = 1) :
    r x (t i) = 0 := by
  obtain ⟨k,ik⟩ := someFar i
  obtain ⟨l,kl,il⟩ := pairFar i k ik
  have jn : j ≠ k := by rintro rfl; simp [f] at ik
  have jm : j ≠ l := by rintro rfl; simp [f] at il
  have ei := h.cap _ _ (dT (a.mem i) i)
  rw [sharedBit _ _ (a.mem i)] at ei
  have di := tight h a i
  rcases h.bit x (t i) with b|b
  · exact b
  let s : Finset V := {x,c k,c l}
  have aux (w : V) (hw : w ∈ s) : r (c i) w * r (t i) w = 1 := by
    simp only [s,Finset.mem_insert, Finset.mem_singleton] at hw
    rw [h.sym (t i) w]
    rcases hw with rfl|rfl|rfl
    · rw [e,b,one_mul]
    · rw [far_edge h a ik,hitsO h a (tO k i ((far_sym k i).trans ik)),one_mul]
    · rw [far_edge h a il,hitsO h a (tO l i ((far_sym l i).trans il)),one_mul]
  have low : (3 : ℤ) ≤ dot r (c i) (t i) := by
    calc
      _ = ∑ _w ∈ s, (1 : ℤ) := by simp [s,diff jn m (a.mem k),diff jm m (a.mem l),
        diff kl (a.mem k) (a.mem l)]
      _ = ∑ w ∈ s, r (c i) w * r (t i) w := Finset.sum_congr rfl (fun w hw => (aux w hw).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => mul_nonneg (by rcases h.bit (c i) z with g|g <;> omega)
          (by rcases h.bit (t i) z with g|g <;> omega))
  rcases h.bit (c i) (t i) with g|g <;> omega

theorem centralWitness : ∃ x ∈ S 0, r (c 3) x = 1 ∧ r (c 4) x = 1 := by
  have f : far 3 4 = true := by decide
  obtain ⟨ne,b⟩ := apart 3 4 (by decide) _ (a.mem 3) _ (a.mem 4)
  have u := h.cap _ _ ne
  rw [b,far_edge h a f,far_eq h a f] at u
  have pos : ∃ x, r (c 3) x = 1 ∧ r (c 4) x = 1 := by
    by_contra no
    have zero : dot r (c 3) (c 4) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      rcases h.bit (c 3) w with e|e
      · rw [e,zero_mul]
      rcases h.bit (c 4) w with g|g
      · rw [g,mul_zero]
      exact False.elim (no ⟨_,e,g⟩)
    omega
  obtain ⟨w,wi,wj⟩ := pos
  refine ⟨w,?_,wi,wj⟩
  have hs : ∀ l, l = (0 : I) ∨ (far 3 l = true ∧ far 4 l = false) ∨
      (far 4 l = true ∧ far 3 l = false) := by decide +kernel
  rcases partition w with m|⟨l,m⟩
  · rw [hitsT h a m] at wi wj
    have u : w ∈ O 3 := by split at wi <;> first | assumption | contradiction
    have v : w ∈ O 4 := by split at wj <;> first | assumption | contradiction
    exact False.elim (Finset.disjoint_left.mp (far_O 3 4 f) u v)
  rcases hs l with rfl|⟨g,e⟩|⟨g,e⟩
  · exact m
  · rw [force h a g m wi,matc h a e] at wj; contradiction
  · rw [force h a g m wj,matc h a e] at wi; contradiction

theorem obstruction : False := by
  obtain ⟨w,m,e,f⟩ := centralWitness h a
  have ne : w ≠ c 0 := by
    intro eq
    rw [eq,matc h a (show far 3 0 = false by decide)] at e
    contradiction
  have oneS := just h a (noT m) (leaves h a m ne)
  have h3 := forbid h a (by decide : far 3 0 = false) m e
  have h4 := forbid h a (by decide : far 4 0 = false) m f
  have h0 : r w (t 0) = 0 := by
    have le := Finset.single_le_sum (f := r (t 0)) (fun z _ => by
      rcases h.bit (t 0) z with z|z <;> omega) m
    change r (t 0) w ≤ ct r (t 0) (S 0) at le
    rw [h.ts,if_pos rfl] at le
    rw [h.sym]
    rcases h.bit (t 0) w with z|z <;> omega
  have aux : ∀ z ∈ T ∩ col 0, z = t 0 ∨ z = t 3 ∨ z = t 4 := by decide +kernel
  have zt : ct r w (T ∩ col 0) = 0 := by
    refine Finset.sum_eq_zero fun z mz => ?_
    rcases aux z mz with rfl|rfl|rfl <;> assumption
  have sum := h.mix 0 _ m 0
  have ds : Disjoint (S 0) (T ∩ col 0) := (dST 0).mono_right Finset.inter_subset_left
  unfold ct at sum oneS zt
  rw [cspec,Finset.sum_union ds,oneS,zt,far_self] at sum
  norm_num at sum

omit a in
theorem impossible : False := by
  choose c hc hd using center_exists h
  exact obstruction h (show Centers r c from ⟨hc,hd⟩)
#print axioms impossible

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
