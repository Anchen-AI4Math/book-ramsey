module
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

/-- Split a domain on one proposed row. The leaves either invoke the
ordinary AC checker or force an entire listed table. -/
inductive Front where
  | close (c : Cert)
  | split (i : J) (u : ℕ) (yes no : Front)
  | surv (k : ℕ)

def dropRow (D : State) (i : J) (u : ℕ) : State :=
  put D i ((D i).filter (· != u))

def pass (t : Choice) (rows : List (List ℕ)) : State → Front → Bool
  | D, .close c => check t D c
  | D, .split i u yes no =>
    pass t rows (put D i [u]) yes && pass t rows (dropRow D i u) no
  | D, .surv k =>
    decide (k < rows.length) && decide (∀ i : J, D i = [(rows.getD k []).getD i.val 0])

theorem pass_sound {t : Choice} {x y : List ℕ} {rows : List (List ℕ)} {D : State}
    {c : Front} {f : J → ℕ} (ok : pass t rows D c = true) (h : Fit t x y f)
    (mem : Retains D f) :
    ∃ s ∈ rows, ∀ i : J, f i = s.getD i.val 0 := by
  induction c generalizing D with
  | close c =>
    rw [pass] at ok
    exact (checkAt_sound ok h mem).elim
  | split i u yes no ih₁ ih₂ =>
    rw [pass,Bool.and_eq_true] at ok
    by_cases he : f i = u
    · apply ih₁ ok.1
      intro j
      by_cases hj : j = i
      · subst j; simp [put,he]
      simpa [put,hj] using mem j
    · apply ih₂ ok.2
      intro j
      by_cases hj : j = i
      · subst j; simpa [dropRow,put,he] using mem i
      simpa [dropRow,put,hj] using mem j
  | surv k =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨rows.getD k [],?_,?_⟩
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ok.1]
      exact List.getElem_mem _
    intro i
    have m := mem i
    rw [ok.2 i,List.mem_singleton] at m
    exact m

#print axioms pass_sound
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
