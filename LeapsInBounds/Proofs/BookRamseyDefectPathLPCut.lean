module
public import LeapsInBounds.Proofs.BookRamseyDefectPathLPCol
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator
local instance : NeZero p.n := ⟨by decide⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Dual
variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}
  {t : Choice}

abbrev Terms := List (ℤ × V × V)
def legal (L : Terms) := ∀ u ∈ L, u.2.1 ∈ outside ∧ u.2.2 ∈ outside ∧
  (u.2.1 = u.2.2 ∨ 0 ≤ u.1)
instance (L : Terms) : Decidable (legal L) := by unfold legal; infer_instance

def value (f : V → ℤ) : Terms → ℤ
  | [] => 0
  | (n,i,j)::xs => n * (f i * f j) + value f xs

def bound (t : Choice) (R : V → V → ℤ) : Terms → ℤ
  | [] => 0
  | (n,i,j)::xs => n * (if i = j then e15 t R i else gap15 R i j) + bound t R xs

def checks (L : Terms) (e lo : ℤ) : Bool :=
  (List.range 8).all fun z => (options z).all fun x => (options z).all fun y =>
    if center x y z = 3-e then decide (lo ≤ value (line x y z) L) else true

theorem checks_ok {L : Terms} {e lo : ℤ} {x y z : ℕ} (h : checks L e lo = true)
    (hv : Valid e x y z) : lo ≤ value (line x y z) L := by
  simp only [checks,List.all_eq_true] at h
  simpa only [hv.2.2.2,if_true,decide_eq_true_eq] using h _ hv.1 _ hv.2.1 _ hv.2.2.1

theorem agree {f g : V → ℤ} (h : ∀ i ∈ outside, f i = g i)
    {L : Terms} (ok : legal L) : value f L = value g L := by
  induction L with
  | nil => rfl
  | cons u xs ih =>
    obtain ⟨n,i,j⟩ := u
    obtain ⟨hi,hj,_⟩ := ok _ List.mem_cons_self
    rw [value,value,h i hi,h j hj,ih (fun u hu => ok _ (List.mem_cons_of_mem _ hu))]

variable {R : V → V → ℤ} (hr : Reduced a b t)
  (hR : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = R i j)
include hr hR

theorem diag (i : V) (hi : i ∈ outside) :
    (∑ w ∈ E, row b i w * row b i w) = e15 t R i := by
  have he : (∑ w ∈ E, row b i w * row b i w) = ∑ w ∈ E, row b i w := by
    refine Finset.sum_congr rfl fun w _ => ?_
    have : row b i w = 0 ∨ row b i w = 1 := hr.1.hA.binary _ _
    rcases this with e|e <;> rw [e] <;> decide
  rw [he,show (∑ w ∈ E, row b i w) = onE b a i from empty_neighbours hr.1 i,onE,e15,hr.2.2,ct,ct,
      show Refine.fibre label 3 = {13,14} by decide +kernel,
      show Refine.fibre label 5 = {19,20} by decide +kernel,
      Finset.sum_insert (by decide),Finset.sum_singleton,
      Finset.sum_insert (by decide),Finset.sum_singleton]
  repeat rw [hR i hi _ (by decide +kernel)]

theorem offdiag (i j : V) (hi : i ∈ outside) (hj : j ∈ outside) (hn : i ≠ j) :
    (∑ w ∈ E, row b i w * row b j w) ≤ gap15 R i j := by
  have hs := pair hr.1 i j hn
  rw [← Finset.sum_add_sum_compl E, hR i hi j hj] at hs
  have ht : (∑ w ∈ Eᶜ, row b i w * row b j w) =
      (outside.map fun w => R i w * R j w).sum := by
    rw [show Eᶜ = outside.toFinset by decide +kernel,
        List.sum_toFinset _ (show outside.Nodup by decide +kernel)]
    exact congrArg List.sum (List.map_congr_left fun w hw => by rw [hR i hi w hw,hR j hj w hw])
  rw [ht] at hs
  have hd : 0 ≤ d b i j := deficit_nonnegative hr.1.hA _ _
  rw [gap15,if_neg hn]
  omega

theorem upper {L : Terms} (ok : legal L) :
    (∑ w ∈ E, value (fun i => row b i w) L) ≤ bound t R L := by
  induction L with
  | nil => simp [value,bound]
  | cons u xs ih =>
    obtain ⟨n,i,j⟩ := u
    obtain ⟨hi,hj,hn⟩ := ok _ List.mem_cons_self
    simp only [value,Finset.sum_add_distrib,← Finset.mul_sum,bound]
    refine add_le_add ?_ (ih (fun u hu => ok _ (List.mem_cons_of_mem _ hu)))
    split
    · rename_i e
      subst j
      rw [diag hr hR i hi]
    · rename_i e
      exact mul_le_mul_of_nonneg_left (offdiag hr hR i j hi hj e) (hn.resolve_left e)

theorem exclude (L : Terms) (lo : ℤ)
    (ok : legal L ∧ checks L 0 lo = true ∧ bound t R L < 7*lo ∧
        (∀ w ∈ E, w ≠ t.2.1 ∧ w ≠ t.2.2)) : False := by
  have hx : (∑ _w ∈ E, lo) ≤ ∑ w ∈ E, value (fun i => row b i w) L := by
    refine Finset.sum_le_sum fun w hw => ?_
    obtain ⟨x,y,z,hv,he⟩ := column hr w hw
    have hh := ok.2.2.2 w hw
    rw [hr.2.2,if_neg (by tauto)] at hv
    rw [agree he ok.1]
    exact checks_ok ok.2.1 hv
  rw [Finset.sum_const,nsmul_eq_mul,show E.card = 7 by decide +kernel] at hx
  exact ok.2.2.1.not_ge (hx.trans (upper hr hR ok.1))
#print axioms exclude

end Dual
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
