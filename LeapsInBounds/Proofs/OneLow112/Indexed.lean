module
public import LeapsInBounds.Proofs.OneLow112.Bulk
public import LeapsInBounds.Proofs.OneLow112.Index112
public import LeapsInBounds.Proofs.OneLow112.SurvTree
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open LeapsInBounds.Proofs.BookRamseyOneLow112

def Indexed (d : List ℕ) := ∀ ms, validDecomp112 d ms = true → Covered index112 ms

theorem cons_indexed {x : List ℕ} {xs : List (List ℕ)} (hx : Indexed x)
    (hs : ∀ d ∈ xs, Indexed d) : ∀ d ∈ x::xs, Indexed d := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl|m
  · exact hx
  · exact hs d m

def project : BTree (List ℕ × Cert112) → BTree (List ℕ)
  | .empty => .empty
  | .node l v r => .node (project l) v.1 (project r)

theorem project_keys (cs : BTree (List ℕ × Cert112)) :
    (project cs).toList = cs.toList.map Prod.fst := by
  induction cs with
  | empty => rfl
  | node l v r il ir => simp only [project,BTree.toList,il,ir,List.map_append,List.map_cons]

theorem certify_from_global {cs : BTree (List ℕ × Cert112)} {d : List ℕ}
    (same : index112 = project cs)
    (stageC : ∀ M ∈ cs.toList.map Prod.fst, ∃ c : Cert112, check112 (cfg112 M) (initState112 M) c = true)
    (cover : Indexed d) (ms : List ℕ) (hv : validDecomp112 d ms = true) :
    ∃ (s : Bool) (rot : Fin 8) (c : Cert112),
      let a := permMasks16 s rot.val ms
      check112 (cfg112 a) (initState112 a) c = true := by
  obtain ⟨a,pa,s,r,ha⟩ := cover ms hv
  have e : permMasks16 s r.val ms = permMasks16 s r.val a := by
    unfold permMasks16
    exact ((List.mergeSort_perm _ _).trans ((pa.map _).trans (List.mergeSort_perm _ _).symm)).eq_of_pairwise
      (fun x y _ _ h k => le_antisymm h k) (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _)
  rw [same,project_keys] at ha
  obtain ⟨c,h⟩ := stageC _ ha
  exact ⟨s,r,c,by dsimp only; rw [e]; exact h⟩
#print axioms certify_from_global
end LeapsInBounds.Proofs.OneLow112.Packed
