module
public import LeapsInBounds.Proofs.OneLow112.SurvTree
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Prefix
open LeapsInBounds.Proofs.BookRamseyOneLow112
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def fan (b : ℕ) (f : ℕ → Bool) : Bool :=
  f 0 && (b == 0 || (f 1 && (b == 1 || (f 2 && (b == 2 || f 3)))))

def advance (a b c : ℕ) (f : ℕ → Bool) : Bool :=
  fan (min c (min (3-a) (3-b))) f

def last (a c : ℕ) (f : ℕ → Bool) : Bool :=
  let x := 3-a
  if x ≤ c then f x else true

def guardStep (g f : Bool) := if g then f else true

theorem pass {g f : Bool} (h : g = true) (p : guardStep g f = true) : f = true := by
  simpa [guardStep,h] using p

theorem fan_ok {b x : ℕ} {f : ℕ → Bool} (h : x ≤ b) (h' : x ≤ 3)
    (p : fan b f = true) : f x = true := by
  simp only [fan, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at p
  rcases p with ⟨p0,hb|⟨p1,hb|⟨p2,hb|p3⟩⟩⟩ <;> interval_cases x <;> first | assumption | omega

theorem next_ok {a b c x : ℕ} {f : ℕ → Bool} (hc : x ≤ c) (hc' : c ≤ 3)
    (ha : a+x ≤ 3) (hb : b+x ≤ 3) (p : advance a b c f = true) : f x = true :=
  fan_ok (by omega : x ≤ min c (min (3-a) (3-b))) (by omega) p

theorem last_ok {a c x : ℕ} {f : ℕ → Bool} (hc : x ≤ c) (ha : a+x = 3)
    (p : last a c f = true) : f x = true := by
  have e : 3-a = x := by omega
  simpa [last,e,hc] using p

theorem caps {d : List ℕ} (h : validDeficit28 d = true) (k : Fin 28) :
    d.getD k.val 0 ≤ cap8.getD k.val 0 := by
  simp only [validDeficit28,Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.1.1.2 k (List.mem_finRange k))

theorem degree {d : List ℕ} (h : validDeficit28 d = true) (i : Fin 8)
    (ks : List ℕ) (k : ℕ) (tail : List ℕ) (e : incident i.val = ks ++ k :: tail) :
    weight d ks + d.getD k 0 ≤ 3 := by
  have p := incident_weight h i
  rw [e,weight,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at p
  unfold weight
  omega

theorem finish {d : List ℕ} (h : validDeficit28 d = true) (i : Fin 8)
    (ks : List ℕ) (k : ℕ) (e : incident i.val = ks ++ [k]) :
    weight d ks + d.getD k 0 = 3 := by
  have p := incident_weight h i
  rw [e,weight,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at p
  simpa [weight] using p

def quadCols (w : ℕ) := (List.range 28).filter fun k =>
  let p := pairs8.getD k (0,0)
  w.testBit p.1 && w.testBit p.2

theorem quad {d : List ℕ} (h : validDeficit28 d = true) (w : ℕ) (m : w ∈ w4Masks) :
    decide (weight d (quadCols w) + 8 ≤ weight cap8 (quadCols w)) = true := by
  simp only [validDeficit28,Bool.and_eq_true] at h
  have p := List.all_eq_true.mp h.2 w m
  unfold quad4SubOK at p
  unfold quadCols
  rw [weight_filter, weight_filter]
  exact p

theorem lexTake {a b : List ℕ} (h : lexLeNatList a b = true) (k : ℕ) :
    lexLeNatList (a.take k) (b.take k) = true := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    cases a with
    | nil => rfl
    | cons x xs =>
      cases b with
      | nil => contradiction
      | cons y ys =>
        simp only [List.take_succ_cons,lexLeNatList] at h ⊢
        split_ifs at h ⊢ <;> first | rfl | contradiction | exact ih h

theorem materialize {d : List ℕ} (h : validDeficit28 d = true) :
    (List.range 28).map (fun k => d.getD k 0) = d := by
  simp only [validDeficit28,Bool.and_eq_true,beq_iff_eq] at h
  have e := h.1.1.1
  apply List.ext_getElem
  · simp [e]
  · intro i hi hj
    simp [List.getD_eq_getElem?_getD,hj]

theorem lex {d : List ℕ} (h : validDeficit28 d = true) (l : isLexMinD8 d = true)
    (s : Bool) (r : Fin 8) (k : ℕ) :
    lexLeNatList (((List.range 28).take k).map fun j => d.getD j 0)
      (((pairPerm8 s r.val).take k).map fun j => d.getD j 0) = true := by
  rw [List.map_take, List.map_take, materialize h]
  apply lexTake
  exact List.all_eq_true.mp l (s,r) (by cases s <;> simp [auts8])

end LeapsInBounds.Proofs.OneLow112.Prefix
