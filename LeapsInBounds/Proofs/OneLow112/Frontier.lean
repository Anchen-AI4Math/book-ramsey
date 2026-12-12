module
public import LeapsInBounds.Proofs.OneLow112.Indexed
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open LeapsInBounds.Proofs.BookRamseyOneLow112

/-- The entire prefix is part of the subproblem, including repeated masks. -/
def Branch (keys : BTree (List ℕ)) (n r : ℕ) (acc : List ℕ) : Prop :=
  ∀ ms : List ℕ, ms.length = n → ms.length ≤ 16 → (∀ m ∈ ms, m ∈ T56) →
    residual ms = r → Covered keys (ms ++ acc)

theorem terminal {keys : BTree (List ℕ)} {n r : ℕ} {acc : List ℕ} {t : Plan}
    (ok : bulk keys 16 n r acc t = true) : Branch keys n r acc := by
  rintro ms rfl le good rfl
  exact bulk_sound keys 16 ms acc t le le good ok

def Frontier (keys : BTree (List ℕ)) (n : ℕ) (xs : List (ℕ × List ℕ)) :=
  ∀ z ∈ xs, Branch keys n z.1 z.2

theorem extend {keys : BTree (List ℕ)} {n r : ℕ} {acc : List ℕ} {xs : List (ℕ × List ℕ)}
    (h : Branch keys n r acc) (tail : Frontier keys n xs) : Frontier keys n ((r,acc)::xs) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|m
  · exact h
  · exact tail _ m

def fans (p k r : ℕ) (acc : List ℕ) (xs : List (ℕ × List ℕ)) : Bool :=
  decide (p < 28) && (digit r p == k) && decide (0 < k) &&
    assign p (fun _ s a => xs.contains (s,a)) k 0 0 r acc

theorem branch {keys : BTree (List ℕ)} {n r p k : ℕ} {acc : List ℕ} {xs : List (ℕ × List ℕ)}
    (ok : fans p k r acc xs = true) (kids : Frontier keys (n-k) xs) :
    Branch keys n r acc := by
  rintro ms rfl le good rfl
  simp only [fans,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have hp := ok.1.1.1
  obtain ⟨tail,a,_,len,g,_,perm,step⟩ :=
    assign_sound hp _ 0 0 ms acc good le ((read_residual le hp).symm.trans ok.1.1.2)
      (fun _ _ _ => Nat.zero_le _) ok.2
  have mem : (residual tail,a) ∈ xs := by simpa using step
  obtain ⟨u,pu,rest⟩ := kids _ mem tail (by omega) (by omega) g rfl
  exact ⟨u,perm.trans pu,rest⟩

theorem indexed_of_branch {d : List ℕ} (h : Branch index112 16 (start d) []) : Indexed d := by
  intro ms v
  obtain ⟨len,g,e⟩ := start_spec v
  simpa using h ms len len.le g e.symm

#print axioms branch
end LeapsInBounds.Proofs.OneLow112.Packed
