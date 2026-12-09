module
public import OuterRowCoverage
public import Init.Data.Nat.Bitwise.Lemmas

@[expose] public section
namespace PackedOuterCoverage
open OuterRowCoverage

def mark : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| mark xs

theorem mark_spec (xs : List Nat) (lo : Nat) :
    (mark xs).testBit lo = true ↔ lo ∈ xs := by
  induction xs with
  | nil => simp [mark]
  | cons x xs ih =>
    simp only [mark, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def unionWords : List Nat → Nat
  | [] => 0
  | x::xs => x ||| unionWords xs

theorem union_has {lo w : Nat} {ws : List Nat} (h : w ∈ ws) (hw : w.testBit lo = true) :
    (unionWords ws).testBit lo = true := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [unionWords, hw]
    · simp [unionWords, ih h]

/-- Band k contains low bytes of population k on the specified bit positions. -/
structure Bands where
  mask : Nat
  words : List Nat

def cost (b : Bands) (lo : Nat) := pop8 (lo &&& b.mask)
def exactWord (b : Bands) (k : Nat) := b.words[k]?.getD 0
def Certified (b : Bands) := ∀ lo < 256, (exactWord b (cost b lo)).testBit lo = true

structure Cut where
  low : Bands
  high : Nat
  cap : Nat

def Legal (c : Cut) (hi lo : Nat) := pop8 (hi &&& c.high) + cost c.low lo ≤ c.cap

def cutWord (c : Cut) (hi : Nat) : Nat :=
  let used := pop8 (hi &&& c.high)
  if used ≤ c.cap then unionWords (c.low.words.take (c.cap-used+1)) else 0

theorem cut_keeps {c : Cut} (cert : Certified c.low) {hi lo : Nat}
    (hl : lo < 256) (ok : Legal c hi lo) : (cutWord c hi).testBit lo = true := by
  unfold Legal at ok
  have holds := cert lo hl
  let k := cost c.low lo
  change ((c.low.words[k]?).getD 0).testBit lo = true at holds
  cases he : c.low.words[k]? with
  | none => simp [he] at holds
  | some w =>
    have hb : k < c.cap - pop8 (hi &&& c.high) + 1 := by dsimp [k]; omega
    have inside : w ∈ c.low.words.take (c.cap-pop8 (hi &&& c.high)+1) := by
      apply List.mem_of_getElem?
      rw [List.getElem?_take_of_lt hb]
      exact he
    simp only [cutWord, if_pos (show pop8 (hi &&& c.high) ≤ c.cap by omega)]
    exact union_has inside (by simpa [he] using holds)

def word (weight : Bands) (cuts : List Cut) (hi : Nat) :=
  cuts.foldr (fun c w => (cutWord c hi) &&& w)
    (if pop8 hi ≤ 6 then exactWord weight (6-pop8 hi) else 0)

theorem kept {weight : Bands} (hw : Certified weight) (cuts : List Cut) {hi lo : Nat}
    (hl : lo < 256) (six : pop8 hi + cost weight lo = 6)
    (valid : ∀ c ∈ cuts, Certified c.low) (legal : ∀ c ∈ cuts, Legal c hi lo) :
    (word weight cuts hi).testBit lo = true := by
  induction cuts with
  | nil =>
    have eq : 6-pop8 hi = cost weight lo := by omega
    simpa [word, eq, show pop8 hi ≤ 6 by omega] using hw lo hl
  | cons c cs ih =>
    have one := cut_keeps (valid c (by simp)) hl (legal c (by simp))
    have rest := ih (fun x hx => valid x (by simp [hx])) (fun x hx => legal x (by simp [hx]))
    change ((cutWord c hi) &&& word weight cs hi).testBit lo = true
    simp [one, rest]

def checkedDomain (weight : Bands) (cuts : List Cut) (domain : List Nat)
    (expected : Nat → List Nat) (hi : Nat) : Bool :=
  (word weight cuts hi == mark (expected hi)) &&
    (expected hi).all (fun lo => domain.contains (256*hi+lo))

theorem domain_of_check {weight : Bands} {cuts : List Cut} {domain : List Nat}
    {expected : Nat → List Nat} (weightOK : Certified weight)
    (tablesOK : ∀ c ∈ cuts, Certified c.low)
    (checked : ∀ h < 256, checkedDomain weight cuts domain expected h = true)
    {hi lo : Nat} (hh : hi < 256) (hl : lo < 256) (six : pop8 hi + cost weight lo = 6)
    (legal : ∀ c ∈ cuts, Legal c hi lo) : 256*hi+lo ∈ domain := by
  have ⟨weq, members⟩ := Bool.and_eq_true_iff.mp (checked hi hh)
  have bit := kept weightOK cuts hl six tablesOK legal
  rw [beq_iff_eq.mp weq] at bit
  exact List.contains_iff_mem.mp (List.all_eq_true.mp members lo ((mark_spec _ _).mp bit))

end PackedOuterCoverage

