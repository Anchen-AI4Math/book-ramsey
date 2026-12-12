module
public import LeapsInBounds.Proofs.OneLow112.Decomposition
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open LeapsInBounds.Proofs.BookRamseyOneLow112
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Five bits per count. The remaining list has at most 16 entries. -/
def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f 0 + 32 * pack (fun i => f (i+1)) n

def digit (r i : ℕ) := r / (32 ^ i) % 32

theorem read_pack (f : ℕ → ℕ) (h : ∀ i, f i < 32) (n i : ℕ) (lt : i < n) :
    digit (pack f n) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [digit,pack,Nat.mod_eq_of_lt (h 0)]
    | succ i =>
      unfold digit
      rw [pack,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (h 0),Nat.zero_add]
      exact ih (fun j => f (j+1)) (fun j => h _) i (by omega)

theorem pack_ext (f g : ℕ → ℕ) (n : ℕ) (e : ∀ i < n, f i = g i) :
    pack f n = pack g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,e 0 (by omega),ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i hi => e _ (by omega))]

theorem pack_add (f g : ℕ → ℕ) (n : ℕ) :
    pack (fun i => f i + g i) n = pack f n + pack g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1))]
    omega

def residual (ms : List ℕ) := pack (fun p => ms.countP (hasPair p)) 28

def start (d : List ℕ) := pack (fun p => cap8.getD p 0 - d.getD p 0) 28

theorem start_spec {d ms : List ℕ} (v : validDecomp112 d ms = true) :
    ms.length = 16 ∧ (∀ m ∈ ms, m ∈ T56) ∧ start d = residual ms := by
  simp only [validDecomp112,Bool.and_eq_true,beq_iff_eq] at v
  refine ⟨v.1.1.1, ?_, pack_ext _ _ _ ?_⟩
  · intro m hm
    have z := List.all_eq_true.mp v.1.2 m hm
    simp only [Bool.and_eq_true,decide_eq_true_eq] at z
    exact List.mem_filter.mpr ⟨List.mem_range.mpr z.1,z.2⟩
  · intro i hi
    have z := beq_iff_eq.mp (List.all_eq_true.mp v.2 ⟨i,hi⟩ (List.mem_finRange _))
    change ms.countP (hasPair i) + d.getD i 0 = cap8.getD i 0 at z
    exact (Nat.eq_sub_of_add_eq z).symm

theorem read_residual {ms : List ℕ} (le : ms.length ≤ 16) {i : ℕ} (hi : i < 28) :
    digit (residual ms) i = ms.countP (hasPair i) :=
  read_pack _ (fun _ => lt_of_le_of_lt List.countP_le_length (by omega)) _ _ hi

theorem erase_one {ms tail : List ℕ} {m : ℕ} (e : ms.Perm (m::tail)) :
    residual ms - residual [m] = residual tail := by
  have h : residual ms = residual tail + residual [m] := by
    unfold residual
    rw [← pack_add]
    apply pack_ext
    intro i _
    rw [e.countP_eq]
    simp [List.countP_cons]
  omega

/-- A pivot and a sparse list of children indexed by the triple mask.
At a leaf the label encodes a dihedral witness. -/
inductive Plan where
  | node (label : ℕ) (kids : List (ℕ × Plan))

def Plan.label : Plan → ℕ
  | .node p _ => p

def Plan.child : Plan → ℕ → Plan
  | .node _ kids, m => (kids.lookup m).getD (.node 28 [])

def fits (r m : ℕ) := (maskCols m).all fun q => 0 < digit r q

-- Mathlib's insertionSort body is not exposed across module boundaries.
def push (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: push a bs

def ordered (xs : List ℕ) := xs.foldr push []

theorem ordered_eq (xs : List ℕ) : ordered xs = xs.insertionSort (· ≤ ·) := by
  have aux (x : ℕ) (ys : List ℕ) : push x ys = ys.orderedInsert (· ≤ ·) x := by
    induction ys with
    | nil => simp [push]
    | cons y ys ih => simp only [push,List.orderedInsert_cons,ih]
  unfold ordered
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.foldr_cons,aux,ih,List.insertionSort_cons]

def visit (keys : BTree (List ℕ)) : ℕ → ℕ → List ℕ → Plan → Bool
  | 0, _, acc, t =>
    keys.contains (ordered (acc.map (permMask8 (decide (t.label < 8)) (t.label % 8))))
  | n+1, r, acc, t =>
    let p := t.label
    decide (p < 28) && decide (0 < digit r p) &&
      (byPair56 p).all fun m =>
        if fits r m then visit keys n (r - residual [m]) (m :: acc) (t.child m)
        else true

def Covered (keys : BTree (List ℕ)) (ms : List ℕ) :=
  ∃ a : List ℕ, ms.Perm a ∧ ∃ (s : Bool) (rot : Fin 8), permMasks16 s rot.val a ∈ keys.toList

theorem visit_sound (keys : BTree (List ℕ)) (n : ℕ) (ms acc : List ℕ) (t : Plan)
    (len : ms.length = n) (le : n ≤ 16) (good : ∀ m ∈ ms, m ∈ T56)
    (ok : visit keys n (residual ms) acc t = true) :
    Covered keys (ms ++ acc) := by
  induction n generalizing ms acc t with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero len
    subst ms
    refine ⟨acc,List.Perm.refl _,decide (t.label < 8),⟨t.label % 8,by omega⟩,?_⟩
    unfold permMasks16
    rw [List.mergeSort_eq_insertionSort (· ≤ ·), ← ordered_eq]
    exact BTree.contains_sound ok
  | succ n ih =>
    rw [visit] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have pos := ok.1.2
    rw [read_residual (by omega) ok.1.1] at pos
    obtain ⟨m,hm,hit⟩ := List.countP_pos_iff.mp pos
    have e : ms.Perm (m :: ms.erase m) := List.perm_cons_erase hm
    have fit : fits (residual ms) m = true := by
      apply List.all_eq_true.mpr
      intro q hq
      obtain ⟨hq,hqm⟩ := List.mem_filter.mp hq
      rw [read_residual (by omega) (List.mem_range.mp hq)]
      exact decide_eq_true (List.countP_pos_iff.mpr ⟨m,hm,hqm⟩)
    have step := List.all_eq_true.mp ok.2 m (List.mem_filter.mpr ⟨good m hm,hit⟩)
    rw [if_pos fit,erase_one e] at step
    have hl := e.length_eq
    simp only [List.length_cons] at hl
    obtain ⟨a,pa,rest⟩ := ih (ms.erase m) (m::acc) (t.child m) (by omega) (by omega)
      (fun x hx => good x (List.mem_of_mem_erase hx)) step
    refine ⟨a,?_,rest⟩
    exact (e.append_right acc).trans ((List.perm_middle.symm).trans pa)

theorem covers {d : List ℕ} {keys : BTree (List ℕ)} {t : Plan}
    (ok : visit keys 16 (start d) [] t = true) :
    ∀ ms, validDecomp112 d ms = true → Covered keys ms := by
  intro ms v
  obtain ⟨len,good,e⟩ := start_spec v
  rw [e] at ok
  simpa using visit_sound keys 16 ms [] t len (by decide) good ok

end LeapsInBounds.Proofs.OneLow112.Packed
