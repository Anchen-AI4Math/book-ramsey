module
public import Init

@[expose] public section
namespace RowSearchTree

abbrev History := List (Nat × Nat)
abbrev Domain := Nat → List Nat
abbrev Compatible := Nat → Nat → Nat → Nat → Bool

def options (domain : Domain) (ok : Compatible) (prior : History) (v : Nat) :=
  (domain v).filter (fun r => prior.all (fun e => ok v r e.1 e.2))

/-- Each byte names a pivot; its children follow in domain order. The remainder
is returned only after every child has consumed a complete subtree. -/
def read (vertices : List Nat) (domain : Domain) (ok : Compatible) :
    Nat → History → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _+1, _, [] => none
  | fuel+1, prior, v::bytes =>
    if vertices.contains v && !(prior.any (fun e => e.1 == v)) then
      (options domain ok prior v).foldlM
        (fun tail r => read vertices domain ok fuel ((v,r)::prior) tail) bytes
    else none

def Agrees (vertices : List Nat) (actual : Nat → Nat) (prior : History) :=
  ∀ e ∈ prior, e.1 ∈ vertices ∧ actual e.1 = e.2

theorem actual_option {vs : List Nat} {d : Domain} {ok : Compatible} {a : Nat → Nat}
    (covered : ∀ v ∈ vs, a v ∈ d v)
    (paired : ∀ v ∈ vs, ∀ u ∈ vs, ok v (a v) u (a u) = true)
    {prior : History} (agrees : Agrees vs a prior) {v : Nat} (hv : v ∈ vs) :
    a v ∈ options d ok prior v := by
  apply List.mem_filter.mpr
  refine ⟨covered v hv, List.all_eq_true.mpr ?_⟩
  intro e he
  obtain ⟨hu, eq⟩ := agrees e he
  simpa only [← eq] using paired v hv e.1 hu

private theorem fold_fails {α β : Type} (f : β → α → Option β) {bad : α}
    (fails : ∀ b, f b bad = none) (xs : List α) (h : bad ∈ xs) (start : β) :
    xs.foldlM f start = none := by
  induction xs generalizing start with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · simp [List.foldlM, fails]
    · cases step : f start x with
      | none => simp [List.foldlM, step]
      | some b => simpa [List.foldlM, step] using ih hx b

/-- A consistent realization forces failure along its own child at each pivot.
In particular, returning an empty remainder refutes every such realization. -/
theorem read_sound {vs : List Nat} {d : Domain} {ok : Compatible} {a : Nat → Nat}
    (covered : ∀ v ∈ vs, a v ∈ d v)
    (paired : ∀ v ∈ vs, ∀ u ∈ vs, ok v (a v) u (a u) = true)
    (fuel : Nat) (prior : History) (agrees : Agrees vs a prior) (bytes : List Nat) :
    read vs d ok fuel prior bytes = none := by
  induction fuel generalizing prior bytes with
  | zero => rfl
  | succ fuel ih =>
    cases bytes with
    | nil => rfl
    | cons v rest =>
      simp only [read]
      split
      next test =>
        have hv := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp test).1
        apply fold_fails _ (bad := a v) _ _ (actual_option covered paired agrees hv)
        intro tail
        apply ih
        intro e he
        rcases List.mem_cons.mp he with rfl | h
        · exact ⟨hv,rfl⟩
        · exact agrees e h
      next => rfl

end RowSearchTree
