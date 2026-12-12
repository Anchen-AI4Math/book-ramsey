module
public import LeapsInBounds.Proofs.OneLow112.Packed
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open LeapsInBounds.Proofs.BookRamseyOneLow112
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def choices (p : ℕ) := ((List.range 28).map byPair56).getD p []

theorem choices_eq {p : ℕ} (hp : p < 28) : choices p = byPair56 p := by
  simp [choices,List.getD_eq_getElem?_getD,hp]

/-- A whole pivot is assigned before the continuation can select another one.
A code only selects advice. Even a collision cannot skip the continuation. -/
def assign (p : ℕ) (f : ℕ → ℕ → List ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, code, r, acc => f code r acc
  | k+1, lo, code, r, acc =>
    (choices p).all fun m =>
      if lo ≤ m ∧ fits r m then
        assign p f k m (code*256+m) (r-residual [m]) (m::acc)
      else true

theorem assign_sound {p : ℕ} (hp : p < 28) {f : ℕ → ℕ → List ℕ → Bool}
    (k lo code : ℕ) (ms acc : List ℕ)
    (good : ∀ m ∈ ms, m ∈ T56) (le : ms.length ≤ 16)
    (cnt : ms.countP (hasPair p) = k)
    (floor : ∀ m ∈ ms, hasPair p m = true → lo ≤ m)
    (ok : assign p f k lo code (residual ms) acc = true) :
    ∃ (tail a : List ℕ) (j : ℕ), tail.length + k = ms.length ∧
      (∀ m ∈ tail, m ∈ T56) ∧ tail.countP (hasPair p) = 0 ∧
      (ms ++ acc).Perm (tail ++ a) ∧ f j (residual tail) a = true := by
  induction k generalizing lo code ms acc with
  | zero => exact ⟨ms,acc,code,rfl,good,cnt,List.Perm.refl _,ok⟩
  | succ k ih =>
    have pos : 0 < ms.countP (hasPair p) := by omega
    let S := (ms.filter (hasPair p)).toFinset
    have hn : S.Nonempty := by
      obtain ⟨m,hm,hit⟩ := List.countP_pos_iff.mp pos
      exact ⟨m,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm,hit⟩)⟩
    let m := S.min' hn
    obtain ⟨hm,hit⟩ := List.mem_filter.mp (List.mem_toFinset.mp (show m ∈ S from S.min'_mem hn))
    have e := List.perm_cons_erase hm
    have fit : fits (residual ms) m = true := by
      apply List.all_eq_true.mpr
      intro q hq
      obtain ⟨hq,hqm⟩ := List.mem_filter.mp hq
      rw [read_residual le (List.mem_range.mp hq)]
      exact decide_eq_true (List.countP_pos_iff.mpr ⟨m,hm,hqm⟩)
    have hmem : m ∈ choices p := by
      rw [choices_eq hp]
      exact List.mem_filter.mpr ⟨good m hm,hit⟩
    rw [assign] at ok
    have step := List.all_eq_true.mp ok m hmem
    rw [if_pos ⟨floor m hm hit,fit⟩,erase_one e] at step
    have hl := e.length_eq
    simp only [List.length_cons] at hl
    rw [e.countP_eq,List.countP_cons,if_pos hit] at cnt
    have bound : ∀ x ∈ ms.erase m, hasPair p x = true → m ≤ x := by
      intro x hx ht
      exact S.min'_le x (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_of_mem_erase hx,ht⟩))
    obtain ⟨tail,a,j,len,g,done,perm,ok'⟩ :=
      ih m _ (ms.erase m) (m::acc) (fun x hx => good _ (List.mem_of_mem_erase hx))
        (by omega) (by omega) bound step
    exact ⟨tail,a,j,by omega,g,done,
      (e.append_right acc).trans (List.perm_middle.symm.trans perm),ok'⟩

def leaf (keys : BTree (List ℕ)) (acc : List ℕ) (t : Plan) :=
  keys.contains (ordered (acc.map (permMask8 (decide (t.label < 8)) (t.label % 8))))

def bulk (keys : BTree (List ℕ)) : ℕ → ℕ → ℕ → List ℕ → Plan → Bool
  | 0, _, _, acc, t => leaf keys acc t
  | fuel+1, n, r, acc, t =>
    if n == 0 then leaf keys acc t
    else
      let p := t.label
      let k := digit r p
      decide (p < 28) && decide (0 < k) &&
        assign p (fun j s a => bulk keys fuel (n-k) s a (t.child j)) k 0 0 r acc

theorem leaf_sound {keys : BTree (List ℕ)} {acc : List ℕ} {t : Plan}
    (ok : leaf keys acc t = true) : Covered keys acc := by
  refine ⟨acc,List.Perm.refl _,decide (t.label < 8),⟨t.label % 8,by omega⟩,?_⟩
  unfold permMasks16
  rw [List.mergeSort_eq_insertionSort (· ≤ ·), ← ordered_eq]
  exact BTree.contains_sound ok

theorem bulk_sound (keys : BTree (List ℕ)) (fuel : ℕ) (ms acc : List ℕ) (t : Plan)
    (len : ms.length ≤ fuel) (le : ms.length ≤ 16) (good : ∀ m ∈ ms, m ∈ T56)
    (ok : bulk keys fuel ms.length (residual ms) acc t = true) :
    Covered keys (ms ++ acc) := by
  induction fuel generalizing ms acc t with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (show ms.length = 0 by omega)
    subst ms
    exact leaf_sound (t := t) ok
  | succ fuel ih =>
    rw [bulk] at ok
    split at ok
    · rename_i h
      have e := List.eq_nil_of_length_eq_zero (beq_iff_eq.mp h)
      subst ms
      exact leaf_sound (t := t) ok
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      have pos := ok.1.2
      obtain ⟨tail,a,j,hlen,g,_,perm,step⟩ :=
        assign_sound ok.1.1 _ 0 0 ms acc good le (read_residual le ok.1.1).symm
          (fun _ _ _ => Nat.zero_le _) ok.2
      have e : ms.length - digit (residual ms) t.label = tail.length := by omega
      rw [e] at step
      obtain ⟨u,pu,rest⟩ := ih tail a (t.child j) (by omega) (by omega) g step
      exact ⟨u,perm.trans pu,rest⟩

theorem bulk_covers {d : List ℕ} {keys : BTree (List ℕ)} {t : Plan}
    (ok : bulk keys 16 16 (start d) [] t = true) :
    ∀ ms, validDecomp112 d ms = true → Covered keys ms := by
  intro ms v
  obtain ⟨len,good,e⟩ := start_spec v
  rw [e] at ok
  have step := bulk_sound keys 16 ms [] t len.le len.le good (by rw [len]; exact ok)
  simpa using step

#print axioms bulk_covers
end LeapsInBounds.Proofs.OneLow112.Packed
