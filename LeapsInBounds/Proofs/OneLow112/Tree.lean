module

public import LeapsInBounds.Proofs.BookRamseyOneLow112

@[expose] public section


namespace LeapsInBounds.Proofs.OneLow112

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyOneLow112

/-! ## Balanced binary tree & `O(log N)` lookups -/

inductive BTree (α : Type*) where
  | empty
  | node (l : BTree α) (v : α) (r : BTree α)
  deriving Repr, DecidableEq

def BTree.mem {α : Type*} (x : α) : BTree α → Prop
  | .empty => False
  | .node l v r => x = v ∨ l.mem x ∨ r.mem x

def BTree.toList {α : Type*} : BTree α → List α
  | .empty => []
  | .node l v r => l.toList ++ v :: r.toList

theorem BTree.mem_toList_iff {α : Type*} {x : α} {t : BTree α} :
    x ∈ t.toList ↔ t.mem x := by
  induction t with
  | empty => simp [BTree.toList, BTree.mem]
  | node l v r ihl ihr =>
      simp only [BTree.toList, BTree.mem, List.mem_append, List.mem_cons]
      rw [ihl, ihr]
      tauto

def BTree.all {α : Type*} (p : α → Bool) : BTree α → Bool
  | .empty => true
  | .node l v r => p v && l.all p && r.all p

theorem BTree.all_eq_true_iff {α : Type*} {p : α → Bool} {t : BTree α} :
    t.all p = true ↔ ∀ x, t.mem x → p x = true := by
  induction t with
  | empty => simp [BTree.all, BTree.mem]
  | node l v r ihl ihr =>
      simp only [BTree.all, BTree.mem, Bool.and_eq_true]
      rw [ihl, ihr]
      constructor
      · rintro ⟨⟨hv, hl⟩, hr⟩ x (rfl | hx | hx)
        · exact hv
        · exact hl x hx
        · exact hr x hx
      · intro h
        exact ⟨⟨h v (Or.inl rfl), fun x hx => h x (Or.inr (Or.inl hx))⟩,
          fun x hx => h x (Or.inr (Or.inr hx))⟩

def natListLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then natListLt as bs else decide (a < b)

def BTree.contains (x : List ℕ) : BTree (List ℕ) → Bool
  | .empty => false
  | .node l v r =>
      if x == v then true
      else if natListLt x v then l.contains x
      else r.contains x

theorem BTree.contains_sound {x : List ℕ} {t : BTree (List ℕ)}
    (h : t.contains x = true) : x ∈ t.toList := by
  rw [BTree.mem_toList_iff]
  induction t with
  | empty => simp [BTree.contains] at h
  | node l v r ihl ihr =>
      unfold BTree.contains at h
      by_cases heq : (x == v) = true
      · exact Or.inl (beq_iff_eq.mp heq)
      · rw [if_neg heq] at h
        split_ifs at h
        · exact Or.inr (Or.inl (ihl h))
        · exact Or.inr (Or.inr (ihr h))

def BTree.containsFst {β : Type*} (m : List ℕ) : BTree (List ℕ × β) → Bool
  | .empty => false
  | .node l v r =>
      if m == v.1 then true
      else if natListLt m v.1 then l.containsFst m
      else r.containsFst m

theorem BTree.containsFst_sound {β : Type*} {m : List ℕ} {t : BTree (List ℕ × β)}
    (h : t.containsFst m = true) : m ∈ t.toList.map Prod.fst := by
  suffices hs : ∃ p, t.mem p ∧ p.1 = m by
    rcases hs with ⟨p, hp, rfl⟩
    exact List.mem_map.mpr ⟨p, BTree.mem_toList_iff.mpr hp, rfl⟩
  induction t with
  | empty => simp [BTree.containsFst] at h
  | node l v r ihl ihr =>
      unfold BTree.containsFst at h
      by_cases heq : (m == v.1) = true
      · exact ⟨v, Or.inl rfl, (beq_iff_eq.mp heq).symm⟩
      · rw [if_neg heq] at h
        split_ifs at h
        · obtain ⟨p, hp, hpm⟩ := ihl h; exact ⟨p, Or.inr (Or.inl hp), hpm⟩
        · obtain ⟨p, hp, hpm⟩ := ihr h; exact ⟨p, Or.inr (Or.inr hp), hpm⟩

def certCheckFn (p : List ℕ × Cert112) : Bool :=
  check112 (cfg112 p.1) (initState112 p.1) p.2

theorem cert_of_tree {t : BTree (List ℕ × Cert112)} (ht : t.all certCheckFn = true) :
    ∀ M ∈ t.toList.map Prod.fst, ∃ c : Cert112, check112 (cfg112 M) (initState112 M) c = true := by
  intro M hM
  rcases List.mem_map.mp hM with ⟨⟨M', c⟩, hmem, rfl⟩
  exact ⟨c, (BTree.all_eq_true_iff.mp ht) _ (BTree.mem_toList_iff.mp hmem)⟩
#print axioms cert_of_tree
end LeapsInBounds.Proofs.OneLow112
