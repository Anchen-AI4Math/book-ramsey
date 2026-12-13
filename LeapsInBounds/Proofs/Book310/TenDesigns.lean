module
public import LeapsInBounds.Proofs.SevenLowFinish
public import LeapsInBounds.Proofs.BookRamseyDegreeTenFinish
public import LeapsInBounds.Proofs.BookRamseyDefectPentaForkJoin
public import LeapsInBounds.Proofs.OneLow112.Finish112
public import LeapsInBounds.Proofs.BookRamseyDefectFour
public import LeapsInBounds.Proofs.Book310.Platform
@[expose] public section


/-! The open cases are explicit hypotheses of the forward construction.
The converse uses the same avoidance semantics, including the empty-set
convention in the numeric definition. -/
namespace BookRamsey.TenDesigns

open LeapsInBounds.Proofs
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.BookRamsey (UpperBound)

def remaining : List QModel :=
  Five.six.map Five.Design.model ++ fourCases.map ThreeCase.model

theorem count : remaining.length = 10 := by decide +kernel

def Excluded (q : QModel) : Prop :=
  ∀ (A : Fin 25 → Fin 25 → ℤ)
    (a : Fin q.m ≃ {u // u ∈ lowVertices A})
    (b : Fin q.n ≃ {u // u ∈ Finset.univ \ lowVertices A}),
    ¬ RealizedQuot q A a b

def Closed : Prop := ∀ q ∈ remaining, Excluded q

theorem upper_of_closed (h : Closed) : UpperBound 3 10 25 := by
  apply BookRamseyDegreeTenFinish.upper_bound_3_10_25_of_max_nine
  apply SevenLowFinish.maxNineFamilies_of_remaining
  refine ⟨?_,?_,OneLow112.Packed.exclude_112⟩
  · intro A ha cap edges
    obtain ⟨c,hc,a,b,hr,_⟩ := Five.cover_110_six ha (degrees_eight_or_nine ha cap) edges
    exact h c.model (List.mem_append_left _ (List.mem_map_of_mem hc)) A a b hr
  · intro A ha cap edges
    obtain ⟨c,hc,a,b,hr,_⟩ := cover_111_four ha (degrees_eight_or_nine ha cap) edges
    exact h c.model (List.mem_append_right _ (List.mem_map_of_mem hc)) A a b hr

variable {n : ℕ}

theorem forces_of_upper (h : UpperBound 3 10 n) : Forces 3 10 n := by
  intro g hg
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => g i j = true
      symm := ⟨by intro i j e; exact (hg.1 i j).symm.trans e⟩
      loopless := ⟨fun i e => Bool.false_ne_true ((hg.2 i).symm.trans e)⟩ }
  have blue {i j : Fin n} (e : Gᶜ.Adj i j) : g i j = false := by
    exact Bool.eq_false_iff.mpr e.2
  rcases h G with r|b
  · obtain ⟨i,j,he,s,hs,hw⟩ := r
    refine Or.inl ⟨i,j,G.ne_of_adj he,he,s,?_,hs⟩
    intro k hk
    obtain ⟨hi,hj⟩ := hw k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(G.ne_of_adj hi).symm,
      (G.ne_of_adj hj).symm,hi,hj⟩
  · obtain ⟨i,j,he,s,hs,hw⟩ := b
    refine Or.inr ⟨i,j,Gᶜ.ne_of_adj he,blue he,s,?_,hs⟩
    intro k hk
    obtain ⟨hi,hj⟩ := hw k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Gᶜ.ne_of_adj hi).symm,
      (Gᶜ.ne_of_adj hj).symm,blue hi,blue hj⟩

theorem no_matrix (h : Forces 3 10 n) (A : Fin n → Fin n → ℤ)
    (ha : Avoiding 2 9 A) : False := by
  let g : Coloring n := fun i j => decide (A i j = 1)
  have hs : Simple g := ⟨fun i j => by simp [g,ha.symm i j],fun i => by simp [g,ha.loopless]⟩
  have blue {i j : Fin n} (e : g i j = false) : A i j = 0 := by
    exact (ha.binary i j).resolve_right (of_decide_eq_false e)
  have lower (B : Fin n → Fin n → ℤ) (i j : Fin n) (s : Finset (Fin n))
      (nn : ∀ x y, 0 ≤ B x y) (ok : ∀ k ∈ s, B i k = 1 ∧ B k j = 1) :
      (s.card : ℤ) ≤ common B i j := by
    have e : (∑ k ∈ s, B i k * B k j) = (s.card : ℤ) := by
      calc
        _ = ∑ _k ∈ s, (1 : ℤ) := Finset.sum_congr rfl fun k hk => by
          rw [(ok k hk).1,(ok k hk).2,one_mul]
        _ = _ := by simp
    rw [← e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun k _ _ => mul_nonneg (nn i k) (nn k j))
  rcases h g hs with r|b
  · obtain ⟨i,j,_,he,s,hp,hc⟩ := r
    have hu := ha.red_cap i j (of_decide_eq_true he)
    have hl := lower A i j s (fun x y => by have := ha.binary x y; omega) (by
      intro k hk
      obtain ⟨_,_,_,hi,hj⟩ := Finset.mem_filter.mp (hp hk)
      exact ⟨of_decide_eq_true hi,(ha.symm k j).trans (of_decide_eq_true hj)⟩)
    omega
  · obtain ⟨i,j,ij,he,s,hp,hc⟩ := b
    have hu := ha.blue_cap i j ij (blue he)
    have hl := lower (blueAdj A) i j s (by
      intro x y
      have := ha.binary x y
      unfold blueAdj
      split <;> omega) (by
      intro k hk
      obtain ⟨_,ki,kj,hi,hj⟩ := Finset.mem_filter.mp (hp hk)
      simp [blueAdj,ki.symm,kj,ha.symm k j,blue hi,blue hj])
    omega

theorem upper_of_forces (h : Forces 3 10 n) : UpperBound 3 10 n :=
  upperBound_of_no_avoiding (by norm_num : (3 : ℤ) = 2+1)
    (by norm_num : (10 : ℤ) = 9+1) (no_matrix h)

theorem upper_iff : UpperBound 3 10 25 ↔ Closed :=
  ⟨fun h _ _ A _ _ hr => no_matrix (forces_of_upper h) A hr.hA,upper_of_closed⟩

theorem exact_iff : Ramsey 3 10 = 25 ↔ Closed := by
  let S : Set ℕ := {n | Forces 3 10 n}
  change sInf S = 25 ↔ Closed
  constructor
  · intro he
    have hs : S.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn,Nat.sInf_empty] at he
      omega
    have hf : Forces 3 10 (sInf S) := Nat.sInf_mem hs
    rw [he] at hf
    exact upper_iff.mp (upper_of_forces hf)
  · intro hc
    have h : 25 ∈ S := forces_of_upper (upper_of_closed hc)
    have hn : Forces 3 10 (sInf S) := Nat.sInf_mem ⟨25,h⟩
    exact le_antisymm (Nat.sInf_le h) (platform_lower.le_of_upperBound (upper_of_forces hn))

#print axioms upper_iff
#print axioms exact_iff
end BookRamsey.TenDesigns
