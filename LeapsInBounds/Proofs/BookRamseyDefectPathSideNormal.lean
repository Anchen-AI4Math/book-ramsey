module
public import LeapsInBounds.Proofs.BookRamseyDefectPathCodes
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private abbrev U := Fin 6
private abbrev Edges := List (U × U)

private def simpleSides : List Edges := [
  [(0,2),(1,2),(3,4),(3,5)],
  [(0,2),(2,4),(1,3),(3,5)],
  [(0,2),(2,5),(1,3),(3,4)],
  [(1,2),(2,4),(0,3),(3,5)],
  [(1,2),(2,5),(0,3),(3,4)],
  [(2,4),(2,5),(0,3),(1,3)],
  [(0,1),(2,4),(2,3),(3,5)],
  [(0,1),(2,5),(2,3),(3,4)],
  [(0,4),(1,2),(2,3),(3,5)],
  [(0,4),(2,5),(2,3),(1,3)],
  [(0,5),(1,2),(2,3),(3,4)],
  [(0,5),(2,4),(2,3),(1,3)],
  [(1,4),(0,2),(2,3),(3,5)],
  [(1,4),(2,5),(2,3),(0,3)],
  [(1,5),(0,2),(2,3),(3,4)],
  [(1,5),(2,4),(2,3),(0,3)]]

private def specialSides : List Edges := [
  [(0,1),(1,2),(2,3),(3,5)],
  [(0,1),(1,3),(2,3),(2,5)],
  [(0,2),(1,2),(1,3),(3,5)],
  [(0,2),(2,3),(1,3),(1,5)],
  [(0,3),(1,3),(1,2),(2,5)],
  [(0,3),(2,3),(1,2),(1,5)]]

private def positive (R : Six) (es : Edges) : Prop := ∀ e ∈ es, R e.1 e.2 = 1

private theorem simple_ok (R : Six) (h : fork R ∨ chain R) :
    ∃ es ∈ simpleSides, positive R es := by
  simp only [simpleSides,List.exists_mem_cons_iff,List.mem_nil_iff,false_and,exists_false,
    or_false,positive,List.forall_mem_cons,false_implies,forall_const,and_true]
  simpa only [fork,chain,or_assoc] using h

private theorem special_ok (R : Six) (h : line R) :
    ∃ es ∈ specialSides, positive R es := by
  simp only [specialSides,List.exists_mem_cons_iff,List.mem_nil_iff,false_and,exists_false,
    or_false,positive,List.forall_mem_cons,false_implies,forall_const,and_true]
  exact h

private def rawSides (t : Choice) (i : I) :=
  if val t.1 (pos i 4) = 0 then simpleSides else specialSides

/-- Swaps in the three ordinary pairs, or permutations of the three
internal vertices of a special path. The marking test below checks each use. -/
private def maps : List (List U) := [
  [0,1,2,3,4,5],[1,0,2,3,4,5],[0,1,3,2,4,5],[0,1,2,3,5,4],
  [1,0,3,2,4,5],[1,0,2,3,5,4],[0,1,3,2,5,4],[1,0,3,2,5,4],
  [0,2,1,3,4,5],[0,2,3,1,4,5],[0,3,1,2,4,5],[0,3,2,1,4,5]]

private def π (s : List U) (j : U) := s.getD j.val 0
private def tag (t : Choice) (x : V) :=
  (label x, val t.1 x, decide (x = t.2.1 ∨ x = t.2.2))

private theorem permutations :
    ∀ s ∈ maps, ∀ j k : U, π s j = π s k → j = k := by decide +kernel

private theorem orbits :
    ∀ t ∈ twelve, ∀ i : I, i ≠ c → ∀ es ∈ rawSides t i,
      ∃ s ∈ maps, (∀ j : U, tag t (pos i (π s j)) = tag t (pos i j)) ∧
        ∃ z ∈ sideGraphs t i, ∀ j k : U, (z.getD j.val 0).testBit k.val = true →
          (π s j,π s k) ∈ es ∨ (π s k,π s j) ∈ es := by decide +kernel

private def entry (z : List ℕ) (j k : U) : ℤ :=
  if (z.getD j.val 0).testBit k.val then 1 else 0

private theorem degrees_ok :
    ∀ t ∈ twelve, ∀ i : I, i ≠ c → ∀ z ∈ sideGraphs t i, ∀ j : U,
      (∑ k, entry z j k) = 2 - p.incM (pos i j) c - val t.1 (pos i j) := by decide +kernel

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}
  {t : Choice}

private theorem preserve (hr : Reduced a b t) (σ : Equiv.Perm V)
    (hs : ∀ x, tag t (σ x) = tag t x) : Reduced a (σ.trans b) t := by
  have hσ (x) : label (σ x) = label x := congrArg Prod.fst (hs x)
  refine ⟨relabel hr.1 σ hσ,?_,?_⟩
  · funext x
    change row b (σ v) (σ x) = _
    rw [fix_v σ hσ,hr.2.1]
    exact congrArg (fun z => z.2.1) (hs x)
  · intro x
    change μ a b (σ x) = _
    rw [hr.2.2]
    have e : (σ x = t.2.1 ∨ σ x = t.2.2) ↔ (x = t.2.1 ∨ x = t.2.2) :=
      by
        have eq : decide (σ x = t.2.1 ∨ σ x = t.2.2) = decide (x = t.2.1 ∨ x = t.2.2) :=
          congrArg (fun z => z.2.2) (hs x)
        constructor
        · intro h
          exact of_decide_eq_true (eq.symm.trans (decide_eq_true h))
        · intro h
          exact of_decide_eq_true (eq.trans (decide_eq_true h))
    simp only [e]

/-- Once every positive bit is realized, equality of the six row sums
precludes any additional edges. -/
private theorem exact_side (ht : t ∈ twelve) (hr : Reduced a b t)
    (i : I) (hi : i ≠ c) (z : List ℕ) (hz : z ∈ sideGraphs t i)
    (hits : ∀ j k : U, (z.getD j.val 0).testBit k.val = true → localRow b i j k = 1) :
    Matches (localRow b i) z := by
  intro j k
  have deg : (∑ u, localRow b i j u) = 2 - p.incM (pos i j) c - val t.1 (pos i j) := by
    have hs := sum_side i hi (row b (pos i j))
    change (∑ u, localRow b i j u) = inside b i (pos i j) at hs
    rw [hs,side_degree hr.1 hi ((indexed i hi).1 j),
      show row b (pos i j) v = row b v (pos i j) from hr.1.hA.symm _ _,hr.2.1]
  have H : ∀ u ∈ Finset.univ, 0 ≤ localRow b i j u - entry z j u := by
    intro u _
    unfold entry
    split
    · rename_i e
      rw [hits j u e, sub_self]
    · have : localRow b i j u = 0 ∨ localRow b i j u = 1 := hr.1.hA.binary _ _
      omega
  have eq : ∑ u, (localRow b i j u - entry z j u) = 0 := by
    rw [Finset.sum_sub_distrib,deg,degrees_ok t ht i hi z hz j,sub_self]
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg H).mp eq k (Finset.mem_univ _))

private theorem normalize_side (ht : t ∈ twelve) (hr : Reduced a b t)
    (i : I) (hi : i ≠ c) :
    ∃ b' z, Reduced (A := A) a b' t ∧ z ∈ sideGraphs t i ∧ Matches (localRow b' i) z ∧
      ∀ x, x ∉ side i → b' x = b x := by
  classical
  have raw : ∃ es ∈ rawSides t i, positive (localRow b i) es := by
    rcases sides_of_reduced ht hr i hi with ⟨h,u⟩|⟨h,u⟩
    · rw [rawSides,if_pos h]; exact simple_ok _ u
    · rw [rawSides,if_neg (show val t.1 (pos i 4) ≠ 0 by omega)]; exact special_ok _ u
  obtain ⟨es,hes,he⟩ := raw
  obtain ⟨s,hs,keep,z,hz,images⟩ := orbits t ht i hi es hes
  let ι : U ↪ V := ⟨pos i,fun _ _ => (indexed i hi).2.1 _ _⟩
  have inj : Function.Injective (π s) := fun _ _ => permutations s hs _ _
  let τ : Equiv.Perm U := Equiv.ofBijective (π s) (Finite.injective_iff_bijective.mp inj)
  let σ : Equiv.Perm V := τ.viaEmbedding ι
  have at_pos (j) : σ (pos i j) = pos i (π s j) := τ.viaEmbedding_apply ι j
  have elsewhere (x) (hx : x ∉ Set.range ι) : σ x = x :=
    τ.viaEmbedding_apply_of_notMem ι x hx
  have perm (x) : tag t (σ x) = tag t x := by
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨j,rfl⟩ := hx
      change tag t (σ (pos i j)) = _
      rw [at_pos]
      exact keep j
    · rw [elsewhere x hx]
  have hr' := preserve hr σ perm
  refine ⟨σ.trans b,z,hr',hz,exact_side ht hr' i hi z hz ?_,?_⟩
  · intro j k hk
    change row b (σ (pos i j)) (σ (pos i k)) = 1
    rw [at_pos,at_pos]
    rcases images j k hk with H|H
    · exact he _ H
    · exact (hr.1.hA.symm _ _).trans (he _ H)
  · intro x hx
    change b (σ x) = b x
    apply congrArg b
    apply elsewhere
    rintro ⟨j,rfl⟩
    exact hx ((indexed i hi).1 j)

theorem normal_sides (ht : t ∈ twelve) (hr : Reduced a b t) :
    ∃ b' x y, Reduced (A := A) a b' t ∧ x ∈ sideGraphs t l ∧ y ∈ sideGraphs t r ∧
      Matches (localRow b' l) x ∧ Matches (localRow b' r) y := by
  obtain ⟨b₁,x,h₁,hx,ex,_⟩ := normalize_side ht hr l (by decide)
  obtain ⟨b₂,y,h₂,hy,ey,fix⟩ := normalize_side ht h₁ r (by decide)
  refine ⟨b₂,x,y,h₂,hx,hy,?_,ey⟩
  intro j k
  have out : ∀ u, pos l u ∉ side r := by decide +kernel
  unfold localRow row
  rw [fix _ (out j),fix _ (out k)]
  exact ex j k

#print axioms normal_sides
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
