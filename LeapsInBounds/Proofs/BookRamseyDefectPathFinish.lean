module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTight
public import LeapsInBounds.Proofs.BookRamseyDefectPathFull

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

local instance : NeZero p.n := ⟨by decide⟩


variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}
  {t : Choice} {f : J → ℕ}

def switchB (x : Bool) : Equiv.Perm V :=
  if x then Equiv.swap 7 8 else Equiv.refl _

def permitted (t : Choice) (x : Bool) : Bool :=
  decide (∀ i : V, label (switchB x i) = label i ∧
    val t.1 (switchB x i) = val t.1 i ∧
    (switchB x i = t.2.1 ∨ switchB x i = t.2.2 ↔ i = t.2.1 ∨ i = t.2.2))

theorem switch_reduced (hr : Reduced a b t) (x : Bool) (ok : permitted t x = true) :
    Reduced a ((switchB x).trans b) t := by
  unfold permitted at ok
  rw [decide_eq_true_eq] at ok
  have h := ok
  have hl (i) := (h i).1
  refine ⟨relabel hr.1 _ hl,?_,?_⟩
  · funext i
    change row b (switchB x v) (switchB x i) = _
    rw [fix_v _ hl,hr.2.1,(h i).2.1]
  · intro i
    change μ a b (switchB x i) = _
    rw [hr.2.2]
    simp only [(h i).2.2]

inductive Finish where
  | cut (s : List V)
  | combo (h : Dual) (extra : List V)
  | full (i : ℕ) (swap : Bool)

def checked (t : Choice) (L : List (List ℕ)) (R : V → V → ℤ) : Finish → Bool
  | .cut s => decide s.Nodup && s.all (fun i => decide (i ∈ outside)) && !(passes15 t R s)
  | .combo h e => validAugmented t R h e
  | .full i x => decide (i < L.length) && permitted t x &&
      outside.all (fun u => outside.all fun v =>
        R (switchB x u) (switchB x v) == fullRow (L.getD i []) u v)

def ClosedFull (a : I ≃ {u // u ∈ lowVertices A}) (t : Choice) (L : List (List ℕ)) : Prop :=
  ∀ {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}} {z : List ℕ}, Reduced a b t → z ∈ L →
    (∀ i ∈ outside, ∀ j ∈ outside, row b i j = fullRow z i j) → False

theorem checked_sound {L : List (List ℕ)} (lp : ClosedFull a t L) (hr : Reduced a b t)
    {R : V → V → ℤ} (hR : ∀ i ∈ outside, ∀ j ∈ outside, row b i j = R i j)
    (c : Finish) (ok : checked t L R c = true) : False := by
  cases c with
  | cut s =>
    simp only [checked,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
    exact Bool.false_ne_true (ok.2.symm.trans (cut15 hr hR s ok.1.1 ok.1.2))
  | combo h e => exact validAugmented_sound hr hR _ _ ok
  | full i x =>
    simp only [checked,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    have hi := ok.1.1
    have mem : L.getD i [] ∈ L := by
      rw [show L.getD i [] = L[i] by simp [List.getD,hi]]
      exact List.getElem_mem _
    apply lp (switch_reduced hr x ok.1.2) mem
    have h : ∀ x, ∀ u ∈ outside, switchB x u ∈ outside := by decide +kernel
    intro u hu v hv
    exact (hR _ (h x u hu) _ (h x v hv)).trans (ok.2 u hu v hv)

def checkFinish (t : Choice) (L : List (List ℕ)) (f : J → ℕ) (cuts : List Finish) : Bool :=
  let m := countB t f
  let gs := tightColumns t m
  (gs.length == cuts.length) && (gs.zip cuts).all fun z =>
    checked t L (extend t f z.1 (innerB m)) z.2

theorem checkFinish_sound {L : List (List ℕ)} (lp : ClosedFull a t L) (hr : Reduced a b t) (ht : t ∈ twelve)
    (hf : ∀ i, Represents b i (f i)) {cuts : List Finish}
    (ok : checkFinish t L f cuts = true) : False := by
  have he := (columns_cover hr ht hf).1
  have hg := tight_cover hr ht hf
  simp only [checkFinish,Bool.and_eq_true,beq_iff_eq] at ok
  let gs := tightColumns t (countB t f)
  obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp hg
  have hc : i < cuts.length := ok.1 ▸ hi
  have pair : (firstB b,cuts[i]) ∈ gs.zip cuts := by
    have hl : i < (gs.zip cuts).length := by simp [gs,hi,hc]
    have hp := List.getElem_mem (l := gs.zip cuts) hl
    simpa only [List.getElem_zip,gs,hi'] using hp
  have H := List.all_eq_true.mp ok.2 _ pair
  have R := extend_eq hr hf
  rw [he] at R
  exact checked_sound lp hr R _ H

#print axioms checkFinish_sound
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
