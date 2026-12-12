module
public import LeapsInBounds.Proofs.OneLow112.PackedGraph
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open LeapsInBounds.Proofs.BookRamseyOneLow112

/-- Keep the pivot out of the filter closure, allowing reduction to share
the 28 menus and the corresponding column lists across the entire proof. -/
def menus : List (List ℕ) := (List.range 28).map byPair56

def menu (p : ℕ) := menus.getD p []

theorem menu_eq {p : ℕ} (hp : p < 28) : menu p = byPair56 p := by
  simp [menu,menus,List.getD_eq_getElem?_getD,hp]

def quick (keys : BTree (List ℕ)) : ℕ → ℕ → List ℕ → Plan → Bool
  | 0, _, acc, t =>
    keys.contains (ordered (acc.map (permMask8 (decide (t.label < 8)) (t.label % 8))))
  | n+1, r, acc, t =>
    let p := t.label
    decide (p < 28) && decide (0 < digit r p) &&
      (menu p).all fun m =>
        if fits r m then quick keys n (r - residual [m]) (m :: acc) (t.child m)
        else true


theorem quick_eq (keys : BTree (List ℕ)) (n r : ℕ) (acc : List ℕ) (t : Plan) :
    quick keys n r acc t = visit keys n r acc t := by
  induction n generalizing r acc t with
  | zero => rfl
  | succ n ih =>
    by_cases h : t.label < 28
    · simp only [quick,visit,menu_eq h,ih]
    · simp [quick,visit,h]

theorem certify {d : List ℕ} {keys : BTree (List ℕ)} {t : Plan}
    {cs : BTree (List ℕ × Cert112)}
    (hk : quick keys 16 (start d) [] t = true)
    (hc : cs.all certCheckFn = true)
    (hs : keys.all (fun m => cs.containsFst m) = true) :
    Certified d := by
  rw [quick_eq] at hk
  intro ms hv
  obtain ⟨a,pa,s,r,ha⟩ := covers hk ms hv
  have e : permMasks16 s r.val ms = permMasks16 s r.val a := by
    unfold permMasks16
    exact ((List.mergeSort_perm _ _).trans ((pa.map _).trans (List.mergeSort_perm _ _).symm)).eq_of_pairwise
      (fun x y _ _ h k => le_antisymm h k) (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _)
  have hm := BTree.all_eq_true_iff.mp hs _ (BTree.mem_toList_iff.mp ha)
  obtain ⟨c,h⟩ := cert_of_tree hc _ (BTree.containsFst_sound hm)
  exact ⟨s,r,c,by dsimp only; rw [e]; exact h⟩

theorem join {x : List ℕ} {xs : List (List ℕ)} (h : Certified x)
    (hs : ∀ y ∈ xs, Certified y) : ∀ y ∈ x::xs, Certified y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|ht
  · exact h
  · exact hs _ ht

end LeapsInBounds.Proofs.OneLow112.Packed
