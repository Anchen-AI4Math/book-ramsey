module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaArcCheck
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Arc
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
  {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}


def D (b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) (i j : V) :=
  deficit 2 9 A (b i).1 (b j).1
def T : Finset V := {x,y,z}
def weight (i : Fin p.m) : ℤ := if i.val = 2 then 2 else 1
theorem wt : ∀ j : V,
    (∑ i, weight i * p.incM j i) ≤ 2 + (if j ∈ T then 2 else 0) ∧
    (if j ∈ T then 1 else 0) ≤ p.incM j ⟨2,by decide⟩ := by decide +kernel

theorem td : ∀ v ∈ T, p.rho v = 7 ∧ (∑ i, weight i * p.baseTheta v i) = 18 ∧
    p.baseTheta v ⟨2,by decide⟩ = 3 := by decide +kernel

theorem tight : ∀ i : Fin p.m, p.rem i.val = 0 := by decide +kernel

variable (hr : RealizedQuot p A a b)
include hr

theorem mix (i : Fin p.m) (v : V) : deficit 2 9 A (a i).1 (b v).1 = 0 := by
  have he := rem_eq_mix_sum hr i
  rw [tight, Nat.cast_zero] at he
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => deficit_nonnegative hr.hA _ _)).mp
    he.symm v (Finset.mem_univ v)

theorem col (v : V) (i : Fin p.m) : (∑ j, p.incM j i * D b v j) = p.baseTheta v i := by
  have h := quotient_column_bounds hr v i
  simp only [mix hr,tight,mul_zero,Finset.sum_const_zero,Nat.cast_zero,add_zero,sub_zero] at h
  exact le_antisymm h.2 h.1

theorem tot (v : V) : (∑ j, D b v j) = p.rho v := by
  simpa only [D,mix hr,Finset.sum_const_zero,sub_zero] using quotient_row_budget hr v

theorem triples (v : V) (hv : v ∈ T) :
    2 ≤ D b v x + D b v y + D b v z ∧ D b v x + D b v y + D b v z ≤ 3 := by
  obtain ⟨h1,h2,h3⟩ := td v hv
  simp_rw [← col hr v,Finset.mul_sum] at h2
  rw [Finset.sum_comm] at h2
  have low := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_right (wt j).1 (show 0 ≤ D b v j from deficit_nonnegative hr.hA _ _)
  simp_rw [Finset.sum_mul,mul_assoc,add_mul,ite_mul,zero_mul] at low
  rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum,tot hr,h1,
      ← Finset.sum_filter,← Finset.mul_sum] at low
  have up := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_right (wt j).2 (show 0 ≤ D b v j from deficit_nonnegative hr.hA _ _)
  rw [col hr, h3] at up
  simp only [ite_mul,zero_mul,one_mul,← Finset.sum_filter] at up
  have h : (∑ j ∈ Finset.univ.filter (fun u => u ∈ T), D b v j) =
      D b v x + (D b v y + D b v z) := by
    rw [show Finset.univ.filter (fun u => u ∈ T) = T by ext; simp]
    unfold T
    rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  omega

theorem positive : 1 ≤ D b x y ∧ 1 ≤ D b x z ∧ 1 ≤ D b y z := by
  have a1 := triples hr x (by decide)
  have a2 := triples hr y (by decide)
  have a3 := triples hr z (by decide)
  unfold D at *
  rw [deficit_diag hr.hA] at a1
  rw [deficit_diag hr.hA,deficit_symm hr.hA (b y).1 (b x).1] at a2
  rw [deficit_diag hr.hA,deficit_symm hr.hA (b z).1 (b x).1,
    deficit_symm hr.hA (b z).1 (b y).1] at a3
  omega

theorem outside (v : V) (hv : v = e ∨ v = f) (j : V) (hj : j ≠ e) (hk : j ≠ f) :
    D b v j = 0 := by
  have all : ∀ l : V, l ≠ e → l ≠ f → ∃ i, p.incM l i = 1 := by decide +kernel
  obtain ⟨i,h⟩ := all j hj hk
  have z0 : p.baseTheta v i = 0 := by
    have hs : ∀ t : Fin p.m, p.baseTheta e t = 0 ∧ p.baseTheta f t = 0 := by decide +kernel
    rcases hv with rfl|rfl
    · exact (hs i).1
    · exact (hs i).2
  have le := Finset.single_le_sum (f := fun u => p.incM u i * D b v u)
      (fun u _ => mul_nonneg (by unfold QModel.incM; split <;> decide)
        (deficit_nonnegative hr.hA _ _)) (Finset.mem_univ j)
  rw [h,one_mul,col hr,z0] at le
  exact le_antisymm le (deficit_nonnegative hr.hA _ _)

theorem matchEF : D b e f = 1 := by
  have h := tot hr e
  rw [Finset.sum_eq_single f,show p.rho e = 1 by decide] at h
  · exact h
  · intro j _ hj
    by_cases he : j = e
    · subst j; exact deficit_diag hr.hA _
    exact outside hr e (.inl rfl) j he hj
  · simp

end Five.Arc
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
