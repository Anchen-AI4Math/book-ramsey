module
public import LeapsInBounds.Proofs.OneLow112.Bulk005_010
public import LeapsInBounds.Proofs.OneLow112.CertChunk01
public import LeapsInBounds.Proofs.OneLow112.CertChunk06
public import LeapsInBounds.Proofs.OneLow112.CertChunk13
public import LeapsInBounds.Proofs.OneLow112.CertChunk20
public import LeapsInBounds.Proofs.OneLow112.CertChunk21
public import LeapsInBounds.Proofs.OneLow112.CertChunk34
public import LeapsInBounds.Proofs.OneLow112.CertChunk43
public import LeapsInBounds.Proofs.OneLow112.CertChunk47
public import LeapsInBounds.Proofs.OneLow112.CertChunk54
public import LeapsInBounds.Proofs.OneLow112.CertChunk58

@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open LeapsInBounds.Proofs.BookRamseyOneLow112
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def graft {α : Type} : BTree α → BTree α → BTree α
  | .empty, b => b
  | .node l v r, b => .node l v (graft r b)

theorem graft_all {α : Type} (a b : BTree α) (p : α → Bool) :
    (graft a b).all p = (a.all p && b.all p) := by
  induction a with
  | empty => simp [graft,BTree.all]
  | node l v r _ ih => simp only [graft,BTree.all,ih,Bool.and_assoc]

def Resolved (d : List ℕ) : Prop :=
  ∀ ms, validDecomp112 d ms = true →
    ∃ (s : Bool) (rot : Fin 8) (c : Cert112),
      let a := permMasks16 s rot.val ms
      check112 (cfg112 a) (initState112 a) c = true

theorem resolve {d : List ℕ} {t : Plan} {cs : BTree (List ℕ × Cert112)}
    (hc : cs.all certCheckFn = true)
    (hk : bulk (project cs) 16 16 (start d) [] t = true) : Resolved d := by
  intro ms hv
  obtain ⟨a,pa,s,r,ha⟩ := bulk_covers hk ms hv
  have e : permMasks16 s r.val ms = permMasks16 s r.val a := by
    unfold permMasks16
    exact ((List.mergeSort_perm _ _).trans ((pa.map _).trans (List.mergeSort_perm _ _).symm)).eq_of_pairwise
      (fun x y _ _ h k => le_antisymm h k) (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _)
  rw [project_keys] at ha
  obtain ⟨c,h⟩ := cert_of_tree hc _ ha
  exact ⟨s,r,c,by dsimp only; rw [e]; exact h⟩

theorem cons_resolved {x : List ℕ} {xs : List (List ℕ)} (h : Resolved x)
    (hs : ∀ y ∈ xs, Resolved y) : ∀ y ∈ x::xs, Resolved y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|ht
  · exact h
  · exact hs _ ht

def selected : BTree (List ℕ × Cert112) := (graft certTree01 (graft certTree06 (graft certTree13 (graft certTree20 (graft certTree21 (graft certTree34 (graft certTree43 (graft certTree47 (graft certTree54 (graft certTree58 .empty))))))))))
theorem selected_ok : selected.all certCheckFn = true := by
  simp only [selected,graft_all,certTree01_ok, certTree06_ok, certTree13_ok, certTree20_ok, certTree21_ok, certTree34_ok, certTree43_ok, certTree47_ok, certTree54_ok, certTree58_ok,BTree.all,Bool.and_self]
theorem resolved9 : Resolved [0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0] :=
  resolve (t := Pivot9.t97) selected_ok (by decide +kernel)
theorem resolved8 : Resolved [0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 0, 0, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0] :=
  resolve (t := Pivot8.t59) selected_ok (by decide +kernel)
theorem resolved7 : Resolved [0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  resolve (t := Pivot7.t78) selected_ok (by decide +kernel)
theorem resolved6 : Resolved [0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 0, 0, 1, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0] :=
  resolve (t := Pivot6.t35) selected_ok (by decide +kernel)
theorem resolved5 : Resolved [0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0] :=
  resolve (t := Pivot5.t20) selected_ok (by decide +kernel)

theorem resolved005_010 : ∀ d ∈ (surv828.drop 5).take 5, Resolved d :=
  (cons_resolved resolved5 (cons_resolved resolved6 (cons_resolved resolved7 (cons_resolved resolved8 (cons_resolved resolved9 (show ∀ d ∈ ([] : List (List ℕ)), Resolved d by simp))))))
#print axioms resolved005_010
end LeapsInBounds.Proofs.OneLow112.Packed
