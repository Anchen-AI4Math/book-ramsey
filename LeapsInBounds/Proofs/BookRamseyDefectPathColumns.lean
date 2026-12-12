module
public import LeapsInBounds.Proofs.BookRamseyDefectPathFifteen

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

local instance : NeZero p.n := ⟨by decide⟩

def candidates (n : ℤ) : List ℤ :=
  if n = 0 then [0] else if n = 1 then [0,1] else if n = 2 then [1] else []

def choicesB (m : J → ℤ) : List J → List (List ℤ)
  | [] => [[]]
  | i :: s => (candidates (m i)).flatMap fun u => (choicesB m s).map (u :: ·)

private theorem choicesB_mem {g q m : J → ℤ}
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hm : ∀ i, g i + q i = m i) (s : List J) :
    s.map g ∈ choicesB m s := by
  induction s with
  | nil => simp [choicesB]
  | cons i s ih =>
    rw [List.map_cons,choicesB]
    refine List.mem_flatMap.mpr ⟨g i,?_,List.mem_map_of_mem ih⟩
    have := hg i
    have := hq i
    have := hm i
    unfold candidates
    split_ifs <;> simp <;> omega

def innerB (m : J → ℤ) := 2 - (m 4 + m 5 + m 10 + m 11)/2

def admissible (β : ℤ) (g : J → ℤ) : Bool :=
  (g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 12 == 2) &&
  (g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 == 2) &&
  (β + g 4 + g 5 + g 10 + g 11 == 2)

def columns (m : J → ℤ) : List (J → ℤ) :=
  ((choicesB m (List.finRange 13)).map fun s i => s.getD i.val 0).filter (admissible (innerB m))

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}
  {t : Choice} {f : J → ℕ}

def countB (t : Choice) (f : J → ℕ) (i : J) := bCount t i (f i)

theorem columns_cover (hr : Reduced a b t) (ht : t ∈ twelve)
    (hf : ∀ i, Represents b i (f i)) :
    row b 7 8 = innerB (countB t f) ∧ firstB b ∈ columns (countB t f) := by
  let g := firstB b
  let q := fun i => row b (off i) 8
  let m := countB t f
  obtain ⟨bg,bq,left,right,cen,cen'⟩ := column_laws hr ht
  change row b 7 8 + g 4 + g 5 + g 10 + g 11 = 2 at cen
  change row b 7 8 + q 4 + q 5 + q 10 + q 11 = 2 at cen'
  have hm (i) : g i + q i = m i := both hr hf i
  have eq : row b 7 8 = innerB m := by
    unfold innerB
    have := hm 4
    have := hm 5
    have := hm 10
    have := hm 11
    omega
  refine ⟨eq,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(List.finRange 13).map g,
    choicesB_mem bg bq hm _,?_⟩,?_⟩⟩
  · funext i
    change ((List.finRange 13).map g).getD i.val 0 = g i
    fin_cases i <;> rfl
  · change admissible (innerB m) g = true
    rw [← eq,admissible]
    simp only [Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨left,right⟩,cen⟩

def checkB (t : Choice) (f : J → ℕ) (cuts : List (List V)) : Bool :=
  let m := countB t f
  let gs := columns m
  (gs.length == cuts.length) && (gs.zip cuts).all fun z =>
    decide z.2.Nodup && z.2.all (fun i => decide (i ∈ outside)) &&
      !(passes15 t (extend t f z.1 (innerB m)) z.2)

theorem checkB_sound (hr : Reduced a b t) (ht : t ∈ twelve)
    (hf : ∀ i, Represents b i (f i)) {cuts : List (List V)}
    (ok : checkB t f cuts = true) : False := by
  obtain ⟨he,hg⟩ := columns_cover hr ht hf
  simp only [checkB,Bool.and_eq_true,beq_iff_eq] at ok
  let gs := columns (countB t f)
  obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp hg
  have hc : i < cuts.length := ok.1 ▸ hi
  have pair : (firstB b,cuts[i]) ∈ gs.zip cuts := by
    have hl : i < (gs.zip cuts).length := by simp [gs,hi,hc]
    have hp := List.getElem_mem (l := gs.zip cuts) hl
    simpa only [List.getElem_zip,gs,hi'] using hp
  have H := List.all_eq_true.mp ok.2 _ pair
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at H
  have R := extend_eq hr hf
  rw [he] at R
  exact Bool.false_ne_true (H.2.symm.trans (cut15 hr R _ H.1.1 H.1.2))

#print axioms checkB_sound
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
