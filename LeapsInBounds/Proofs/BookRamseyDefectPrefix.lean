module
public import LeapsInBounds.Proofs.BookRamseyDefectSite
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple

variable {r d : Mat}

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted

def Strong (r : Mat) := ∀ i ∈ insert v (B ∪ P), ∀ j ∈ insert v (B ∪ P), i ≠ j →
  dot r i j + 2 * r i j ≤ 3

theorem actual_strong {A : Fin 25 → Fin 25 → ℤ}
    {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
    {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}
    (hr : RealizedQuot p A a b) : Strong (fun z w => A (b z).1 (b w).1) := by
  intro i hi j hj hn
  dsimp only
  have H := actual_pair hr i j hn
  have := (show ∀ i ∈ insert v (B ∪ P), ∀ j ∈ insert v (B ∪ P),
    1 ≤ bitCountN p.m (p.M.getD i.val 0 &&& p.M.getD j.val 0) by decide +kernel) i hi j hj
  have := deficit_nonnegative hr.hA (b i).1 (b j).1
  omega

namespace Site
variable (s : Site r) (h : Frame r d)

def lab : Fin 15 → V :=
  ![v,s.n,s.n',s.t,s.t',s.u,s.u',s.c,s.j,s.j',s.p,s.p',s.l,s.l',s.z]

def tab (i j : Fin 15) := r (s.lab i) (s.lab j)

include h

set_option maxHeartbeats 1000000 in
theorem sum_le (f : V → ℤ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f (s.lab i)) ≤ ∑ i, f i := by
  rw [parts h f]
  have hz : f s.z ≤ ∑ z ∈ Z r, f z := Finset.single_le_sum (fun _ _ => hf _) s.hz
  rw [s.hN,s.hT,s.hU,s.hB,s.hP,s.hL]
  simp only [Finset.sum_insert (show s.n ∉ ({s.n'} : Finset V) by simp [s.hn]),
    Finset.sum_insert (show s.t ∉ ({s.t'} : Finset V) by simp [s.ht]),
    Finset.sum_insert (show s.u ∉ ({s.u'} : Finset V) by simp [s.hu]),
    Finset.sum_insert (show s.c ∉ ({s.j,s.j'} : Finset V) by simp [s.hc,s.hc']),
    Finset.sum_insert (show s.j ∉ ({s.j'} : Finset V) by simp [s.hj]),
    Finset.sum_insert (show s.p ∉ ({s.p'} : Finset V) by simp [s.hp]),
    Finset.sum_insert (show s.l ∉ ({s.l'} : Finset V) by simp [s.hl]), Finset.sum_singleton]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f v + (f s.n + (f s.n' + (f s.t + (f s.t' + (f s.u + (f s.u' + (f s.c +
    (f s.j + (f s.j' + (f s.p + (f s.p' + (f s.l + (f s.l' + f s.z))))))))))))) ≤ _
  omega

theorem injective : Function.Injective s.lab := by
  intro i j he
  by_contra hn
  let f : V → ℤ := fun x => if x = s.lab i then 1 else 0
  have H := (Finset.sum_le_sum_of_subset_of_nonneg (s := ({i,j} : Finset (Fin 15)))
    (f := fun k => f (s.lab k)) (Finset.subset_univ _) (fun _ _ _ => by dsimp [f]; split <;> omega)).trans
    (s.sum_le h f (fun _ => by dsimp [f]; split <;> omega))
  rw [Finset.sum_insert (by simp [hn]),Finset.sum_singleton, ← he] at H
  simp [f] at H

omit h in
theorem central (i : Fin 15) (hi : i = 0 ∨ 7 ≤ i.val ∧ i.val ≤ 11) :
    s.lab i ∈ insert v (B ∪ P) := by
  have H : i = 0 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [lab,s.hB,s.hP]

def entry (a : Fin 15 → Fin 15 → ℤ) (i j : Fin 15) := a (min i j) (max i j)

def charge (a : Fin 15 → Fin 15 → ℤ) (i j : Fin 15) (ks : List (Fin 15)) : ℤ :=
  ks.foldl (fun t k => t + (entry a i k + entry a j k - 1)) (2 * a i j)

omit h in
theorem charge_sum (a : Fin 15 → Fin 15 → ℤ) (i j : Fin 15)
    (ks : List (Fin 15)) (hn : ks.Nodup) (x : ℤ) :
    ks.foldl (fun t k => t + (entry a i k + entry a j k - 1)) x =
      x + ∑ k ∈ ks.toFinset, (entry a i k + entry a j k - 1) := by
  induction ks generalizing x with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hn
    rw [List.foldl_cons, ih hn.2, List.toFinset_cons, Finset.sum_insert (by simpa using hn.1)]
    omega

theorem canonical (i j) : entry s.tab i j = s.tab i j := by
  unfold entry tab
  rcases le_total i j with hle|hle
  · rw [min_eq_left hle,max_eq_right hle]
  · rw [min_eq_right hle,max_eq_left hle,h.sym]

theorem charge_le (i j) (ks : List (Fin 15)) (hn : ks.Nodup) :
    charge s.tab i j ks ≤ dot r (s.lab i) (s.lab j) + 2 * s.tab i j := by
  rw [charge, charge_sum _ _ _ _ hn,add_comm]
  apply add_le_add_left
  let f := fun z => r (s.lab i) z * r (s.lab j) z
  have hf : ∀ z, 0 ≤ f z := fun z => mul_nonneg (h.nnr _ _) (h.nnr _ _)
  refine le_trans ?_ (s.sum_le h f hf)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := ks.toFinset)
    (Finset.subset_univ _) (fun k _ _ => hf (s.lab k)))
  refine Finset.sum_le_sum fun k _ => ?_
  rw [s.canonical h,s.canonical h]
  dsimp [tab,f]
  rcases h.bit (s.lab i) (s.lab k) with he|he <;> rw [he] <;>
    rcases h.bit (s.lab j) (s.lab k) with he|he <;> rw [he] <;> decide

theorem charge4 (i j) (ks : List (Fin 15)) (hn : ks.Nodup) (hne : i ≠ j) :
    charge s.tab i j ks ≤ 4 :=
  (s.charge_le h i j ks hn).trans (h.cap _ _ (fun e => hne (s.injective h e)))

theorem charge3 (hs : Strong r) (i j) (ks : List (Fin 15)) (hn : ks.Nodup) (hne : i ≠ j)
    (hi : i = 0 ∨ 7 ≤ i.val ∧ i.val ≤ 11) (hj : j = 0 ∨ 7 ≤ j.val ∧ j.val ≤ 11) :
    charge s.tab i j ks ≤ 3 :=
  (s.charge_le h i j ks hn).trans (hs _ (s.central i hi) _ (s.central j hj)
    (fun e => hne (s.injective h e)))

end Site
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathTriple
