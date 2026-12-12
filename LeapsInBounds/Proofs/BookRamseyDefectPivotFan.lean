module
public import LeapsInBounds.Proofs.BookRamseyDefectForced

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Duo

/-- Only free coordinates branch. Dependent coordinates will be solved by
the mixed equalities and the high degree. -/
def free (n : ℕ) (f : ℕ → Bool) : Bool := (List.range (n+1)).all f

theorem specialize_free {n x : ℕ} {f : ℕ → Bool} (ok : free n f = true)
    (h : x ≤ n) : f x = true :=
  List.all_eq_true.mp ok x (List.mem_range.mpr (by omega))

def accept (rows : List (List ℕ)) (r : List ℕ) (cond : Bool) : Bool :=
  if cond then rows.contains r else true

theorem accept_mem {rows : List (List ℕ)} {r : List ℕ} {cond : Bool}
    (ok : accept rows r cond = true) (h : cond = true) : r ∈ rows := by
  simpa [accept,h] using ok

theorem expand_row (r : List ℕ) (n : ℕ) (e : r.length = n) :
    (List.range n).map (fun j => r.getD j 0) = r := by
  apply List.ext_getElem
  · simp [e]
  · intro i _ hi
    simp [List.getD_eq_getElem?_getD,hi]

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Duo
