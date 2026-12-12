module
public import LeapsInBounds.Proofs.BookRamseyDefectPathCuts13

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- A branch lists children in the order of the current domain, including
repeated values if there are any. No inference is performed implicitly. -/
inductive Cert where
  | empty (i : J)
  | unary (i : J) (next : Cert)
  | prune (i j : J) (next : Cert)
  | prune3 (i j k : J) (next : Cert)
  | fail (s : List J)
  | branch (i : J) (children : List Cert)

abbrev State := J → List ℕ

def put {α : Type} (f : J → α) (i : J) (u : α) : J → α :=
  fun j => if j = i then u else f j

def peek (D : State) (i : J) := (D i).headD 0

def fixedRows (D : State) (s : List J) : Bool := s.all fun i => (D i).length == 1

def moment (t : Choice) (s : List J) (f : J → ℕ) : Bool :=
  let E := (s.map fun i => eCount t i (f i)).sum
  let B := (s.map fun i => bCount t i (f i)).sum
  decide (floorBound (E / 7) 7 E + floorBound (B / 2) 2 B ≤
    (s.map fun i => (s.map fun j => room i (f i) j (f j)).sum).sum)

def compatible (t : Choice) (i j : J) (u w : ℕ) : Bool :=
  (u.testBit j.val == w.testBit i.val) &&
    moment t [i,j] (fun k => if k = i then u else w)

def single (t : Choice) (D : State) (i : J) :=
  put D i ((D i).filter fun u => moment t [i] (fun _ => u))

def prunePair (t : Choice) (D : State) (i j : J) :=
  put D i ((D i).filter fun u => (D j).any (compatible t i j u))

def pruneTriple (t : Choice) (D : State) (i j k : J) :=
  put D i ((D i).filter fun u => moment t [i,j,k] (put (peek D) i u))

/-- Fuel exhaustion always rejects. Each child receives one fixed row.
The length check prevents a truncated zip from dropping any possibility. -/
def checkAt (t : Choice) : ℕ → State → Cert → Bool
  | 0, _, _ => false
  | _+1, D, .empty i => (D i).isEmpty
  | n+1, D, .unary i next => checkAt t n (single t D i) next
  | n+1, D, .prune i j next => decide (i ≠ j) && checkAt t n (prunePair t D i j) next
  | n+1, D, .prune3 i j k next =>
    decide [i,j,k].Nodup && fixedRows D [j,k] && checkAt t n (pruneTriple t D i j k) next
  | _+1, D, .fail s => decide s.Nodup && fixedRows D s && !(moment t s (peek D))
  | n+1, D, .branch i children =>
    ((D i).length == children.length) &&
      ((D i).zip children).all fun z => checkAt t n (put D i [z.1]) z.2

def check (t : Choice) (D : State) (c : Cert) := checkAt t 4096 D c

variable {t : Choice} {x y : List ℕ} {f : J → ℕ} {D : State}

private theorem moment_of_fit (h : Fit t x y f) (s : List J) (hs : s.Nodup)
    (g : J → ℕ) (same : ∀ i ∈ s, g i = f i) : moment t s g = true := by
  have eqE : (s.map fun i => eCount t i (g i)) = (s.map fun i => eCount t i (f i)) :=
    List.map_congr_left fun i hi => by rw [same i hi]
  have eqB : (s.map fun i => bCount t i (g i)) = (s.map fun i => bCount t i (f i)) :=
    List.map_congr_left fun i hi => by rw [same i hi]
  have eqR : (s.map fun i => (s.map fun j => room i (g i) j (g j)).sum) =
      (s.map fun i => (s.map fun j => room i (f i) j (f j)).sum) := by
    refine List.map_congr_left fun i hi => congrArg List.sum (List.map_congr_left fun j hj => ?_)
    rw [same i hi,same j hj]
  unfold moment
  rw [eqE,eqB,eqR]
  exact decide_eq_true (h.2.2 s hs _ _)

def Retains (D : State) (f : J → ℕ) : Prop := ∀ i, f i ∈ D i

private theorem keep (mem : Retains D f) (i : J) {us : List ℕ} (hi : f i ∈ us) :
    Retains (put D i us) f := by
  intro j
  by_cases e : j = i
  · simpa [put,e] using hi
  · simpa [put,e] using mem j

private theorem peek_eq (mem : Retains D f) {s : List J} (fixed : fixedRows D s = true)
    (i : J) (hi : i ∈ s) : peek D i = f i := by
  have len := beq_iff_eq.mp (List.all_eq_true.mp fixed i hi)
  have m := mem i
  obtain ⟨u,e⟩ := List.length_eq_one_iff.mp len
  simp only [e,List.mem_singleton] at m
  simp [peek,e,m]

theorem checkAt_sound {n : ℕ} {c : Cert} (ok : checkAt t n D c = true)
    (h : Fit t x y f) (mem : Retains D f) : False := by
  induction n generalizing c D with
  | zero => contradiction
  | succ n ih =>
    cases c with
    | empty i =>
      have m := mem i
      simp [checkAt] at ok
      simp [ok] at m
    | unary i next =>
      apply ih (c := next) (D := single t D i) ok
      refine keep mem i (List.mem_filter.mpr ⟨mem i,?_⟩)
      exact moment_of_fit h [i] (by simp) _ (by simp)
    | prune i j next =>
      simp only [checkAt,Bool.and_eq_true,decide_eq_true_eq] at ok
      apply ih ok.2
      refine keep mem i (List.mem_filter.mpr ⟨mem i,List.any_eq_true.mpr ⟨f j,mem j,?_⟩⟩)
      exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (h.2.1 i j),
        moment_of_fit h [i,j] (by simp [ok.1]) _ (by simp [Ne.symm ok.1])⟩
    | prune3 i j k next =>
      simp only [checkAt,Bool.and_eq_true,decide_eq_true_eq] at ok
      apply ih ok.2
      refine keep mem i (List.mem_filter.mpr ⟨mem i,?_⟩)
      apply moment_of_fit h _ ok.1.1
      intro z hz
      by_cases e : z = i
      · simp [put,e]
      · rw [put,if_neg e]
        exact peek_eq mem ok.1.2 z ((List.mem_cons.mp hz).resolve_left e)
    | fail s =>
      simp only [checkAt,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
      have pos := moment_of_fit h s ok.1.1 _ (peek_eq mem ok.1.2)
      exact Bool.false_ne_true (ok.2.symm.trans pos)
    | branch i children =>
      simp only [checkAt,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨j,hj,hf⟩ := List.mem_iff_getElem.mp (mem i)
      have hj' : j < children.length := ok.1 ▸ hj
      have pair : (f i,children[j]) ∈ (D i).zip children := by
        have lt : j < ((D i).zip children).length := by simp [hj,hj']
        have hp := List.getElem_mem (l := (D i).zip children) lt
        simpa only [List.getElem_zip,hf] using hp
      exact ih (List.all_eq_true.mp ok.2 _ pair) (keep mem i (by simp))

theorem check_sound {c : Cert} (ok : check t (allowed t x y) c = true) :
    ∀ f, Fit t x y f → False :=
  fun _ h => checkAt_sound ok h h.1

#print axioms checkAt_sound
#print axioms check_sound
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
