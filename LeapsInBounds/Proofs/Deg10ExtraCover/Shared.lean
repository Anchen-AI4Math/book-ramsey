module

public import LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover
public import LeapsInBounds.Proofs.Deg10Certs.All

@[expose] public section

/-!
# Shared Verification Engine for Degree-10 Extra-Vertex Orbit Cover (`g = 14..18`)

Provides GMP-primitive 14-bit counting, structural branch-and-bound option enumeration
(`bbDfs`), 14-bit binary trie pair queries (`MaskTrie`), O(log N) binary lookup trees
(`EntryTree`), and dihedral/extra-permutation witness soundness connecting `ValidExtraTuple`
to `Deg10Certs.allEntries`.
-/

namespace LeapsInBounds.Proofs.Deg10ExtraCover

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycles
open LeapsInBounds.Proofs.BookRamseyDegreeTenCycleCover
open LeapsInBounds.Proofs.Deg10Certs

/-! ## GMP-primitive 14-bit operations -/

def pow2_14 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192
  | n => 2 ^ n

theorem pow2_14_eq (i : ℕ) : pow2_14 i = 2 ^ i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> rfl

def fastBit14 (m i : ℕ) : Bool := (m / pow2_14 i) % 2 == 1

theorem fastBit14_eq_testBit (m i : ℕ) : fastBit14 m i = m.testBit i := by
  unfold fastBit14
  rw [pow2_14_eq, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ i) with h | h <;> simp [h]

def pws14 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192]

def bitCount14 (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 14, if fastBit14 m i then 1 else 0

def interCount14 (p q : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 14, if fastBit14 p i && fastBit14 q i then 1 else 0

def partCount (m b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range b, if fastBit14 m i then 1 else 0

def partInter (m q b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range b, if fastBit14 m i && fastBit14 q i then 1 else 0

private theorem partCount_succ (m b : ℕ) :
    partCount m (b + 1) = partCount m b + (if fastBit14 m b then 1 else 0) := by
  unfold partCount
  rw [Finset.sum_range_succ]

private theorem partInter_succ (m q b : ℕ) :
    partInter m q (b + 1) = partInter m q b + (if fastBit14 m b && fastBit14 q b then 1 else 0) := by
  unfold partInter
  rw [Finset.sum_range_succ]

private theorem partCount_le_bitCount14 (m b : ℕ) (hb : b ≤ 14) :
    partCount m b ≤ bitCount14 m := by
  unfold partCount bitCount14
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hb)

private theorem bitCount14_sub_partCount_le (m b : ℕ) (hb : b ≤ 14) :
    bitCount14 m ≤ partCount m b + (14 - b) := by
  unfold bitCount14 partCount
  have hs : Finset.range 14 = Finset.range b ∪ (Finset.range 14 \ Finset.range b) :=
    (Finset.union_sdiff_of_subset (Finset.range_mono hb)).symm
  have hd : Disjoint (Finset.range b) (Finset.range 14 \ Finset.range b) :=
    Finset.disjoint_sdiff
  rw [hs, Finset.sum_union hd]
  have hle : (∑ i ∈ Finset.range 14 \ Finset.range b, if fastBit14 m i then 1 else 0) ≤
      ∑ _ ∈ Finset.range 14 \ Finset.range b, 1 := by
    refine Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
  have hcard : (Finset.range 14 \ Finset.range b).card = 14 - b := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.range_mono hb), Finset.card_range, Finset.card_range]
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hle
  omega

private theorem diff_le_partDiff_add_remOut (m q b : ℕ) (hb : b ≤ 14) :
    bitCount14 m - interCount14 m q ≤
      (partCount m b - partInter m q b) +
        ((List.range 14).drop b).countP (fun j => !fastBit14 q j) := by
  have hdrop : ((List.range 14).drop b).countP (fun j => !fastBit14 q j) =
      ∑ j ∈ Finset.range 14 \ Finset.range b, if !fastBit14 q j then 1 else 0 := by
    have hdrop_eq : (List.range 14).drop b = (List.range (14 - b)).map (fun k => b + k) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [hdrop_eq, List.countP_map, List.countP_eq_length_filter]
    dsimp only [Function.comp_def]
    have hcard : ((List.range (14 - b)).filter (fun x => !fastBit14 q (b + x))).length =
        ((Finset.range (14 - b)).filter (fun x => !fastBit14 q (b + x) = true)).card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1; ext x; simp [List.mem_range]
    rw [hcard, Finset.card_filter]
    have hbij : (∑ x ∈ Finset.range (14 - b), if !fastBit14 q (b + x) = true then 1 else 0) =
        ∑ j ∈ Finset.range 14 \ Finset.range b, if !fastBit14 q j = true then 1 else 0 := by
      refine Finset.sum_nbij' (fun x => b + x) (fun j => j - b) ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_range] at hx; simp [Finset.mem_sdiff, Finset.mem_range]; omega
      · intro j hj; simp only [Finset.mem_sdiff, Finset.mem_range] at hj; simp; omega
      · intro x _; omega
      · intro j hj; simp only [Finset.mem_sdiff, Finset.mem_range] at hj; omega
      · intro x _; rfl
    simpa using hbij
  rw [hdrop]
  have h1 : ∀ s : Finset ℕ,
      (∑ i ∈ s, if fastBit14 m i && fastBit14 q i then 1 else 0) ≤
        ∑ i ∈ s, if fastBit14 m i then 1 else 0 := by
    intro s
    refine Finset.sum_le_sum (fun i _ => by
      cases fastBit14 m i <;> cases fastBit14 q i <;> simp)
  have hs : Finset.range 14 = Finset.range b ∪ (Finset.range 14 \ Finset.range b) :=
    (Finset.union_sdiff_of_subset (Finset.range_mono hb)).symm
  have hd : Disjoint (Finset.range b) (Finset.range 14 \ Finset.range b) := Finset.disjoint_sdiff
  have hb_part : bitCount14 m = partCount m b + ∑ i ∈ Finset.range 14 \ Finset.range b, if fastBit14 m i then 1 else 0 := by
    unfold bitCount14 partCount; conv_lhs => rw [hs, Finset.sum_union hd]
  have hi_part : interCount14 m q = partInter m q b + ∑ i ∈ Finset.range 14 \ Finset.range b, if fastBit14 m i && fastBit14 q i then 1 else 0 := by
    unfold interCount14 partInter; conv_lhs => rw [hs, Finset.sum_union hd]
  have hle_b := h1 (Finset.range b)
  have htail : (∑ i ∈ Finset.range 14 \ Finset.range b, if fastBit14 m i then 1 else 0) -
      (∑ i ∈ Finset.range 14 \ Finset.range b, if fastBit14 m i && fastBit14 q i then 1 else 0) ≤
      ∑ j ∈ Finset.range 14 \ Finset.range b, if !fastBit14 q j then 1 else 0 := by
    have hsum_le : (∑ i ∈ Finset.range 14 \ Finset.range b, if fastBit14 m i then 1 else 0) ≤
        (∑ i ∈ Finset.range 14 \ Finset.range b, if fastBit14 m i && fastBit14 q i then 1 else 0) +
        (∑ j ∈ Finset.range 14 \ Finset.range b, if !fastBit14 q j then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      cases fastBit14 m i <;> cases fastBit14 q i <;> simp
    omega
  change partInter m q b ≤ partCount m b at hle_b
  have htail2 := h1 (Finset.range 14 \ Finset.range b)
  omega

/-! ## Nibbles for fast checking -/

def nibPop : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4
  | _ => 0

def pop14Fast (m : ℕ) : ℕ :=
  nibPop (m % 16) + nibPop ((m / 16) % 16) + nibPop ((m / 256) % 16) + nibPop ((m / 4096) % 4)

def and4NibPop (a b : ℕ) : ℕ :=
  (if a % 2 == 1 && b % 2 == 1 then 1 else 0) +
  (if (a / 2) % 2 == 1 && (b / 2) % 2 == 1 then 1 else 0) +
  (if (a / 4) % 2 == 1 && (b / 4) % 2 == 1 then 1 else 0) +
  (if (a / 8) % 2 == 1 && (b / 8) % 2 == 1 then 1 else 0)

def interPop14Fast (p q : ℕ) : ℕ :=
  and4NibPop (p % 16) (q % 16) + and4NibPop ((p / 16) % 16) ((q / 16) % 16) +
  and4NibPop ((p / 256) % 16) ((q / 256) % 16) + and4NibPop ((p / 4096) % 4) ((q / 4096) % 4)

private theorem nibPop_eq : ∀ a < 16,
    nibPop a = (if fastBit14 a 0 then 1 else 0) + (if fastBit14 a 1 then 1 else 0) +
      (if fastBit14 a 2 then 1 else 0) + (if fastBit14 a 3 then 1 else 0) := by
  decide

private theorem and4NibPop_eq : ∀ a < 16, ∀ b < 16,
    and4NibPop a b =
      (if fastBit14 a 0 && fastBit14 b 0 then 1 else 0) +
      (if fastBit14 a 1 && fastBit14 b 1 then 1 else 0) +
      (if fastBit14 a 2 && fastBit14 b 2 then 1 else 0) +
      (if fastBit14 a 3 && fastBit14 b 3 then 1 else 0) := by
  decide

private theorem fastBit14_nibble (m r k : ℕ) (hk : k < 4) :
    fastBit14 ((m / 2 ^ (4 * r)) % 16) k = fastBit14 m (4 * r + k) := by
  simp only [fastBit14, pow2_14_eq]
  have h16 : (16 : ℕ) = 2 ^ k * 2 ^ (4 - k) := by
    rw [← Nat.pow_add, show k + (4 - k) = 4 by omega]
  have hdiv : ((m / 2 ^ (4 * r)) % 16) / 2 ^ k = ((m / 2 ^ (4 * r)) / 2 ^ k) % 2 ^ (4 - k) := by
    rw [h16, Nat.mod_mul_right_div_self]
  rw [hdiv]
  have h2pow : 2 ^ (4 - k) = 2 * 2 ^ (3 - k) := by
    rw [show 4 - k = 1 + (3 - k) by omega, Nat.pow_add, Nat.pow_one]
  rw [h2pow, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem fastBit14_top2 (m k : ℕ) (hk : k < 4) :
    fastBit14 ((m / 4096) % 4) k = if k < 2 then fastBit14 m (12 + k) else false := by
  rcases k with _ | _ | k
  · have hlt : (0 : ℕ) < 2 := by omega
    simp only [fastBit14, pow2_14_eq, Nat.pow_zero, Nat.div_one, add_zero, hlt, ↓reduceIte]
    rw [Nat.mod_mod_of_dvd (m / 4096) (by decide : 2 ∣ 4), show (4096 : ℕ) = 2 ^ 12 by decide]
  · have hlt : (1 : ℕ) < 2 := by omega
    simp only [fastBit14, pow2_14_eq, show (0 : ℕ) + 1 = 1 by rfl, Nat.pow_one, hlt, ↓reduceIte]
    rw [show (4 : ℕ) = 2 * 2 by rfl, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul,
      show (4096 * 2 : ℕ) = 2 ^ 13 by decide, Nat.mod_mod, show (12 + 1 : ℕ) = 13 by rfl]
  · simp only [show ¬(k + 2 < 2) by omega, ↓reduceIte, fastBit14, pow2_14_eq]
    have hge : 4 ≤ 2 ^ (k + 2) :=
      le_trans (by norm_num : (4 : ℕ) ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt : (m / 4096) % 4 < 2 ^ (k + 2) := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hge
    rw [Nat.div_eq_of_lt hlt]
    decide

private theorem range14_sum (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range 14, f i) =
      (f 0 + f 1 + f 2 + f 3) + (f 4 + f 5 + f 6 + f 7) +
      (f 8 + f 9 + f 10 + f 11) + (f 12 + f 13) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

theorem pop14Fast_eq (m : ℕ) : pop14Fast m = bitCount14 m := by
  unfold pop14Fast bitCount14
  rw [nibPop_eq (m % 16) (Nat.mod_lt _ (by omega)),
      nibPop_eq ((m / 16) % 16) (Nat.mod_lt _ (by omega)),
      nibPop_eq ((m / 256) % 16) (Nat.mod_lt _ (by omega)),
      nibPop_eq ((m / 4096) % 4) (by have := Nat.mod_lt (m / 4096) (by omega : 0 < 4); omega),
      range14_sum]
  have hn0 : ∀ k < 4, fastBit14 (m % 16) k = fastBit14 m k := fun k hk => by
    simpa using fastBit14_nibble m 0 k hk
  have hn1 : ∀ k < 4, fastBit14 ((m / 16) % 16) k = fastBit14 m (4 + k) := fun k hk => by
    simpa [show (2 ^ (4 * 1) : ℕ) = 16 by norm_num] using fastBit14_nibble m 1 k hk
  have hn2 : ∀ k < 4, fastBit14 ((m / 256) % 16) k = fastBit14 m (8 + k) := fun k hk => by
    simpa [show (2 ^ (4 * 2) : ℕ) = 256 by norm_num] using fastBit14_nibble m 2 k hk
  rw [hn0 0 (by omega), hn0 1 (by omega), hn0 2 (by omega), hn0 3 (by omega),
      hn1 0 (by omega), hn1 1 (by omega), hn1 2 (by omega), hn1 3 (by omega),
      hn2 0 (by omega), hn2 1 (by omega), hn2 2 (by omega), hn2 3 (by omega),
      fastBit14_top2 m 0 (by omega), fastBit14_top2 m 1 (by omega),
      fastBit14_top2 m 2 (by omega), fastBit14_top2 m 3 (by omega)]
  simp

theorem interPop14Fast_eq (p q : ℕ) : interPop14Fast p q = interCount14 p q := by
  unfold interPop14Fast interCount14
  rw [and4NibPop_eq (p % 16) (Nat.mod_lt _ (by omega)) (q % 16) (Nat.mod_lt _ (by omega)),
      and4NibPop_eq ((p / 16) % 16) (Nat.mod_lt _ (by omega)) ((q / 16) % 16) (Nat.mod_lt _ (by omega)),
      and4NibPop_eq ((p / 256) % 16) (Nat.mod_lt _ (by omega)) ((q / 256) % 16) (Nat.mod_lt _ (by omega)),
      and4NibPop_eq ((p / 4096) % 4) (by have := Nat.mod_lt (p / 4096) (by omega : 0 < 4); omega)
        ((q / 4096) % 4) (by have := Nat.mod_lt (q / 4096) (by omega : 0 < 4); omega),
      range14_sum]
  have hn0 : ∀ x k, k < 4 → fastBit14 (x % 16) k = fastBit14 x k := fun x k hk => by
    simpa using fastBit14_nibble x 0 k hk
  have hn1 : ∀ x k, k < 4 → fastBit14 ((x / 16) % 16) k = fastBit14 x (4 + k) := fun x k hk => by
    simpa [show (2 ^ (4 * 1) : ℕ) = 16 by norm_num] using fastBit14_nibble x 1 k hk
  have hn2 : ∀ x k, k < 4 → fastBit14 ((x / 256) % 16) k = fastBit14 x (8 + k) := fun x k hk => by
    simpa [show (2 ^ (4 * 2) : ℕ) = 256 by norm_num] using fastBit14_nibble x 2 k hk
  rw [hn0 p 0 (by omega), hn0 p 1 (by omega), hn0 p 2 (by omega), hn0 p 3 (by omega),
      hn0 q 0 (by omega), hn0 q 1 (by omega), hn0 q 2 (by omega), hn0 q 3 (by omega),
      hn1 p 0 (by omega), hn1 p 1 (by omega), hn1 p 2 (by omega), hn1 p 3 (by omega),
      hn1 q 0 (by omega), hn1 q 1 (by omega), hn1 q 2 (by omega), hn1 q 3 (by omega),
      hn2 p 0 (by omega), hn2 p 1 (by omega), hn2 p 2 (by omega), hn2 p 3 (by omega),
      hn2 q 0 (by omega), hn2 q 1 (by omega), hn2 q 2 (by omega), hn2 q 3 (by omega),
      fastBit14_top2 p 0 (by omega), fastBit14_top2 p 1 (by omega),
      fastBit14_top2 p 2 (by omega), fastBit14_top2 p 3 (by omega),
      fastBit14_top2 q 0 (by omega), fastBit14_top2 q 1 (by omega),
      fastBit14_top2 q 2 (by omega), fastBit14_top2 q 3 (by omega)]
  simp

/-! ## Branch-and-bound option enumeration -/

def colsList : ℕ → List ℕ
  | 7 => [303, 2769, 13338, 1892, 6279, 8440, 16128]
  | 8 => [1103, 4532, 10945, 13338, 1892, 6279, 8440, 16128]
  | 9 => [311, 1738, 14436, 2961, 13338, 1892, 6279, 8440, 16128]
  | _ => []

theorem colsList_spec : ∀ L ∈ ([7, 8, 9] : List ℕ),
    (colsList L).length = L ∧
    (List.range L).all (fun s =>
      (List.range 14).all fun v =>
        fastBit14 ((colsList L).getD s 0) v == fastBit14 ((targetMasks L).getD v 0) s) = true := by
  decide

theorem colsList_bit {L s v : ℕ} (hL : L ∈ ([7, 8, 9] : List ℕ)) (hs : s < L) (hv : v < 14) :
    fastBit14 ((colsList L).getD s 0) v = fastBit14 ((targetMasks L).getD v 0) s := by
  have hsp := (colsList_spec L hL).2
  have hs' := List.all_eq_true.mp hsp s (List.mem_range.mpr hs)
  have hv' := List.all_eq_true.mp hs' v (List.mem_range.mpr hv)
  exact beq_iff_eq.mp hv'

structure BbStep where
  pow : ℕ
  colBits : List ℕ
  remOut : List ℕ
  deriving Repr, Inhabited

def mkBbSteps (cols : List ℕ) : List BbStep :=
  (List.range 14).map fun b =>
    { pow := pow2_14 b
      colBits := cols.map fun c => if fastBit14 c b then 1 else 0
      remOut := cols.map fun c => ((List.range 14).drop b).countP fun j => !fastBit14 c j }

def bbDfs (maxK minK minDiff : ℕ) : List BbStep → ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | [], p, k, inter, acc =>
    if decide (k ≤ maxK) && decide (minK ≤ k) && inter.all (fun i => decide (minDiff ≤ k - i)) then
      p :: acc
    else acc
  | st :: rest, p, k, inter, acc =>
    let remLen := rest.length + 1
    let ok := decide (k ≤ maxK) && decide (minK ≤ k + remLen) &&
      (inter.zip st.remOut).all (fun ir => decide (minDiff ≤ (k - ir.1) + ir.2))
    if !ok then acc
    else
      let inter1 := (inter.zip st.colBits).map (fun ic => ic.1 + ic.2)
      let acc1 := bbDfs maxK minK minDiff rest (p + st.pow) (k + 1) inter1 acc
      bbDfs maxK minK minDiff rest p k inter acc1

private theorem bbDfs_acc_subset (maxK minK minDiff : ℕ) :
    ∀ (steps : List BbStep) (p k : ℕ) (inter acc : List ℕ) {x : ℕ},
      x ∈ acc → x ∈ bbDfs maxK minK minDiff steps p k inter acc := by
  intro steps
  induction steps with
  | nil =>
    intro p k inter acc x hx
    unfold bbDfs
    split_ifs
    · exact List.mem_cons_of_mem _ hx
    · exact hx
  | cons st rest ih =>
    intro p k inter acc x hx
    unfold bbDfs
    dsimp only
    split_ifs
    · exact hx
    · exact ih _ _ _ _ (ih _ _ _ _ hx)

def StepsMatch (cols : List ℕ) : ℕ → List BbStep → Prop
  | b, [] => b = 14
  | b, st :: rest =>
    st.pow = 2 ^ b ∧
    st.colBits = cols.map (fun c => if fastBit14 c b then 1 else 0) ∧
    st.remOut = cols.map (fun c => ((List.range 14).drop b).countP fun j => !fastBit14 c j) ∧
    StepsMatch cols (b + 1) rest

private theorem stepsMatch_mkBbSteps (cols : List ℕ) :
    StepsMatch cols 0 (mkBbSteps cols) := by
  unfold mkBbSteps
  have hgen : ∀ (k : ℕ) (hk : k ≤ 14),
      StepsMatch cols (14 - k)
        (((List.range 14).drop (14 - k)).map fun b =>
          { pow := pow2_14 b
            colBits := cols.map fun c => if fastBit14 c b then 1 else 0
            remOut := cols.map fun c => ((List.range 14).drop b).countP fun j => !fastBit14 c j }) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show 14 - 0 = 14 by rfl, show ((List.range 14).drop 14) = [] by decide, List.map_nil]
      rfl
    | succ k ih =>
      intro hk
      have hlt : 14 - (k + 1) < 14 := by omega
      have hdrop : (List.range 14).drop (14 - (k + 1)) =
          (14 - (k + 1)) :: (List.range 14).drop (14 - k) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp only [List.getElem_range]
        rw [show 14 - (k + 1) + 1 = 14 - k by omega]
      rw [hdrop, List.map_cons]
      refine ⟨pow2_14_eq _, rfl, rfl, ?_⟩
      rw [show 14 - (k + 1) + 1 = 14 - k by omega]
      exact ih (by omega)
  simpa using hgen 14 (le_refl 14)

private theorem stepsMatch_len {cols : List ℕ} {b : ℕ} {steps : List BbStep}
    (hs : StepsMatch cols b steps) : b + steps.length = 14 := by
  induction steps generalizing b with
  | nil => simp only [StepsMatch] at hs; simp [hs]
  | cons _ _ ih =>
    rcases hs with ⟨_, _, _, hrest⟩
    have := ih hrest
    simp only [List.length_cons]
    omega

private theorem mod_pow_succ_bit {m b : ℕ} :
    m % 2 ^ (b + 1) = if fastBit14 m b then m % 2 ^ b + 2 ^ b else m % 2 ^ b := by
  have h1 : m % 2 ^ (b + 1) = m % 2 ^ b + 2 ^ b * ((m / 2 ^ b) % 2) := by
    rw [pow_succ, Nat.mod_mul]
  have hfb : fastBit14 m b = ((m / 2 ^ b) % 2 == 1) := by
    simp [fastBit14, pow2_14_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ b) with h | h <;> simp [hfb, h, h1]

theorem mem_bbDfs_of_stepsMatch (maxK minK minDiff : ℕ) (cols : List ℕ) (m : ℕ)
    (hm : m < 2 ^ 14) (hk_hi : bitCount14 m ≤ maxK) (hk_lo : minK ≤ bitCount14 m)
    (hdiff : ∀ c ∈ cols, minDiff ≤ bitCount14 m - interCount14 m c) :
    ∀ (steps : List BbStep) (b : ℕ) (acc : List ℕ),
      StepsMatch cols b steps →
      m ∈ bbDfs maxK minK minDiff steps (m % 2 ^ b) (partCount m b)
        (cols.map (fun c => partInter m c b)) acc := by
  intro steps
  induction steps with
  | nil =>
    intro b acc hs
    simp only [StepsMatch] at hs
    subst hs
    rw [Nat.mod_eq_of_lt hm]
    unfold bbDfs
    have hp14 : partCount m 14 = bitCount14 m := rfl
    have hi14 : ∀ c, partInter m c 14 = interCount14 m c := fun _ => rfl
    rw [hp14]
    have hok : (decide (bitCount14 m ≤ maxK) && decide (minK ≤ bitCount14 m) &&
        (cols.map (fun c => partInter m c 14)).all (fun i => decide (minDiff ≤ bitCount14 m - i))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map]
      refine ⟨⟨hk_hi, hk_lo⟩, ?_⟩
      rintro _ ⟨c, hc, rfl⟩
      rw [hi14 c]
      exact hdiff c hc
    rw [if_pos hok]
    exact List.mem_cons_self ..
  | cons st rest ih =>
    intro b acc hs
    have hblen := stepsMatch_len hs
    have hb14 : b ≤ 14 := by omega
    rcases hs with ⟨hpow, hcb, hrem, hrest⟩
    unfold bbDfs
    dsimp only
    have hok : (decide (partCount m b ≤ maxK) &&
        decide (minK ≤ partCount m b + (rest.length + 1)) &&
        ((cols.map (fun c => partInter m c b)).zip st.remOut).all
          (fun ir => decide (minDiff ≤ (partCount m b - ir.1) + ir.2))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨le_trans (partCount_le_bitCount14 m b hb14) hk_hi, ?_⟩, ?_⟩
      · have h2 := bitCount14_sub_partCount_le m b hb14
        simp only [List.length_cons] at hblen
        omega
      · intro ir hir
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hir
        have hk_len : k < (List.map (fun c => partInter m c b) cols).length ∧ k < st.remOut.length := by
          rw [List.length_zip] at hk; exact Nat.lt_min.mp hk
        have hkl : k < cols.length := by simpa using hk_len.1
        have h1 : ir.1 = partInter m cols[k] b := by
          have hz := congrArg Prod.fst hget.symm
          rw [List.getElem_zip, List.getElem_map] at hz
          exact hz
        have h2 : ir.2 = ((List.range 14).drop b).countP (fun j => !fastBit14 cols[k] j) := by
          have hz := congrArg Prod.snd hget.symm
          rw [List.getElem_zip] at hz
          dsimp only at hz
          have hd : st.remOut.getD k 0 = st.remOut[k] := by simp [List.getD_eq_getElem?_getD, hk_len.2]
          rw [hz, ← hd, hrem]
          simp [List.getD_eq_getElem?_getD, hkl]
        rw [h1, h2]
        have hd := diff_le_partDiff_add_remOut m cols[k] b hb14
        have hdc := hdiff cols[k] (List.getElem_mem hkl)
        omega
    rw [if_neg (by simp [hok])]
    have hcb_len : st.colBits.length = cols.length := by rw [hcb, List.length_map]
    by_cases hmb : fastBit14 m b = true
    · have hinter_eq : ((cols.map (fun c => partInter m c b)).zip st.colBits).map (fun ic => ic.1 + ic.2) =
          cols.map (fun c => partInter m c (b + 1)) := by
        apply List.ext_getElem (by simp [hcb_len])
        intro k hk1 hk2
        simp only [List.length_map] at hk2
        rw [List.getElem_map, List.getElem_zip, List.getElem_map, List.getElem_map, partInter_succ]
        have hcb_k : st.colBits[k]'(hcb_len ▸ hk2) = if fastBit14 cols[k] b then 1 else 0 := by
          have hd : st.colBits.getD k 0 = st.colBits[k]'(hcb_len ▸ hk2) := by
            simp [List.getD_eq_getElem?_getD, hcb_len ▸ hk2]
          rw [← hd, hcb]
          simp [List.getD_eq_getElem?_getD, hk2]
        rw [hcb_k]
        cases hc : fastBit14 cols[k] b <;> simp [hmb]
      have hmod : m % 2 ^ (b + 1) = m % 2 ^ b + st.pow := by
        rw [mod_pow_succ_bit, if_pos hmb, hpow]
      have hpc : partCount m (b + 1) = partCount m b + 1 := by
        rw [partCount_succ, if_pos hmb]
      have hmem1 := ih (b + 1) acc hrest
      rw [hmod, hpc, ← hinter_eq] at hmem1
      exact bbDfs_acc_subset maxK minK minDiff rest (m % 2 ^ b) (partCount m b)
        (cols.map (fun c => partInter m c b)) _ hmem1
    · have hmod : m % 2 ^ (b + 1) = m % 2 ^ b := by
        rw [mod_pow_succ_bit, if_neg hmb]
      have hpc : partCount m (b + 1) = partCount m b := by
        rw [partCount_succ, Bool.eq_false_iff.mpr hmb]; simp
      have hsame_inter : cols.map (fun c => partInter m c (b + 1)) =
          cols.map (fun c => partInter m c b) := by
        refine List.map_congr_left (fun c _ => ?_)
        rw [partInter_succ, Bool.eq_false_iff.mpr hmb]
        simp
      rw [← hmod, ← hpc, ← hsame_inter]
      exact ih (b + 1) _ hrest

theorem mem_bbDfs_of_valid (maxK minK minDiff : ℕ) (cols : List ℕ) (m : ℕ)
    (hm : m < 2 ^ 14) (hk_hi : bitCount14 m ≤ maxK) (hk_lo : minK ≤ bitCount14 m)
    (hdiff : ∀ c ∈ cols, minDiff ≤ bitCount14 m - interCount14 m c) :
    m ∈ bbDfs maxK minK minDiff (mkBbSteps cols) 0 0 (List.replicate cols.length 0) [] := by
  have h0 := mem_bbDfs_of_stepsMatch maxK minK minDiff cols m hm hk_hi hk_lo hdiff
    (mkBbSteps cols) 0 [] (stepsMatch_mkBbSteps cols)
  have hrep : cols.map (fun c => partInter m c 0) = List.replicate cols.length 0 := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp [partInter]
  have hp0 : partCount m 0 = 0 := rfl
  rw [Nat.pow_zero, Nat.mod_one, hp0, hrep] at h0
  exact h0

/-! ## 14-bit binary trie for `h = 1` pair queries -/

inductive MaskTrie : Type where
  | empty : MaskTrie
  | leaves (ps : List ℕ) : MaskTrie
  | node (t0 t1 : MaskTrie) : MaskTrie
  deriving Repr, Inhabited

def buildTrie : List ℕ → List ℕ → MaskTrie
  | _, [] => .empty
  | [], ps => .leaves ps
  | pw :: pws, ps =>
    .node (buildTrie pws (ps.filter fun p => (p / pw) % 2 == 0))
          (buildTrie pws (ps.filter fun p => (p / pw) % 2 == 1))

def queryTrie : List Bool → MaskTrie → ℕ → List ℕ → List ℕ
  | _, .empty, _, acc => acc
  | _, .leaves ps, _, acc => ps ++ acc
  | [], _, _, acc => acc
  | b0 :: bs, .node t0 t1, rem, acc =>
    let acc1 := queryTrie bs t0 rem acc
    if !b0 then queryTrie bs t1 rem acc1
    else if rem == 0 then acc1
    else queryTrie bs t1 (rem - 1) acc1

def bitsOfPws (pws : List ℕ) (m : ℕ) : List Bool :=
  pws.map fun pw => (m / pw) % 2 == 1

private theorem queryTrie_acc_subset : ∀ (t : MaskTrie) (bs : List Bool) (rem : ℕ) (acc : List ℕ) {x : ℕ},
    x ∈ acc → x ∈ queryTrie bs t rem acc := by
  intro t
  induction t with
  | empty => intro bs rem acc x hx; cases bs <;> exact hx
  | leaves ps => intro bs rem acc x hx; cases bs <;> simp [queryTrie, hx]
  | node t0 t1 ih0 ih1 =>
    intro bs rem acc x hx
    cases bs with
    | nil => exact hx
    | cons b0 bs =>
      unfold queryTrie
      have hx1 := ih0 bs rem acc hx
      split_ifs
      · exact ih1 bs rem _ hx1
      · exact hx1
      · exact ih1 bs (rem - 1) _ hx1

theorem queryTrie_complete (p0 : ℕ) :
    ∀ (pws ps : List ℕ) (rem : ℕ) (acc : List ℕ) {q : ℕ},
      q ∈ ps →
      pws.countP (fun pw => ((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) ≤ rem →
      q ∈ queryTrie (bitsOfPws pws p0) (buildTrie pws ps) rem acc := by
  intro pws
  induction pws with
  | nil =>
    intro ps rem acc q hq _
    cases ps with
    | nil => simp at hq
    | cons a as =>
      rw [List.mem_cons] at hq
      simp only [bitsOfPws, buildTrie, queryTrie, List.mem_append, List.mem_cons]
      tauto
  | cons pw pws ih =>
    intro ps rem acc q hq hcnt
    cases ps with
    | nil => simp at hq
    | cons a as =>
      simp only [bitsOfPws, List.map_cons, buildTrie, queryTrie]
      rw [List.countP_cons] at hcnt
      by_cases hqb : ((q / pw) % 2 == 1) = true
      · have hq1 : q ∈ (a :: as).filter (fun p => (p / pw) % 2 == 1) :=
          List.mem_filter.mpr ⟨hq, hqb⟩
        by_cases hp0 : ((p0 / pw) % 2 == 1) = true
        · have hrem0 : rem ≠ 0 := by
            have hcond : (((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) = true := by
              simp [hp0, hqb]
            simp only [hcond, ↓reduceIte] at hcnt
            omega
          have hcnt' : pws.countP (fun pw => ((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) ≤ rem - 1 := by
            have hcond : (((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) = true := by
              simp [hp0, hqb]
            simp only [hcond, ↓reduceIte] at hcnt
            omega
          have hne : ¬((!((p0 / pw) % 2 == 1)) = true) := by simp [hp0]
          have hremb : ¬((rem == 0) = true) := by simp [hrem0]
          rw [if_neg hne, if_neg hremb]
          exact ih _ (rem - 1) _ hq1 hcnt'
        · have he : (!((p0 / pw) % 2 == 1)) = true := by simp [hp0]
          have hcnt' : pws.countP (fun pw => ((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) ≤ rem := by
            have hcond : (((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) = false := by
              simp [hp0]
            simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcnt
            exact hcnt
          rw [if_pos he]
          exact ih _ rem _ hq1 hcnt'
      · have hqb0 : ((q / pw) % 2 == 0) = true := by
          have h2 := Nat.mod_two_eq_zero_or_one (q / pw)
          rcases h2 with h | h <;> simp_all
        have hq0 : q ∈ (a :: as).filter (fun p => (p / pw) % 2 == 0) :=
          List.mem_filter.mpr ⟨hq, hqb0⟩
        have hcnt' : pws.countP (fun pw => ((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) ≤ rem := by
          have hcond : (((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) = false := by
            simp [hqb]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcnt
          exact hcnt
        have hmem0 := ih _ rem acc hq0 hcnt'
        split_ifs
        · exact queryTrie_acc_subset _ _ _ _ hmem0
        · exact hmem0
        · exact queryTrie_acc_subset _ _ _ _ hmem0

theorem countP_pws14_eq_interCount14 (p0 q : ℕ) :
    pws14.countP (fun pw => ((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) = interCount14 p0 q := by
  have hpws : pws14 = (List.range 14).map pow2_14 := by decide
  rw [hpws, List.countP_map, List.countP_eq_length_filter]
  change (List.filter (fun i => ((p0 / pow2_14 i) % 2 == 1) && ((q / pow2_14 i) % 2 == 1))
    (List.range 14)).length = interCount14 p0 q
  have hcard : ((List.filter (fun i => ((p0 / pow2_14 i) % 2 == 1) && ((q / pow2_14 i) % 2 == 1))
      (List.range 14))).length =
      ((Finset.range 14).filter (fun i => fastBit14 p0 i && fastBit14 q i = true)).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext i
    simp [fastBit14]
  rw [hcard, Finset.card_filter]
  unfold interCount14
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases hb1 : fastBit14 p0 i <;> cases hb2 : fastBit14 q i <;> simp

/-! ## Binary entry tree and orbit-witness verification -/

inductive EntryTree : Type where
  | leaf (M : List ℕ) : EntryTree
  | node (sz : ℕ) (l r : EntryTree) : EntryTree
  deriving Repr, Inhabited

def EntryTree.get : EntryTree → ℕ → List ℕ
  | .leaf M, _ => M
  | .node sz l r, idx => if idx < sz then l.get idx else r.get (idx - sz)

def EntryTree.toList : EntryTree → List (List ℕ)
  | .leaf M => [M]
  | .node _ l r => l.toList ++ r.toList

theorem EntryTree.get_mem_toList (t : EntryTree) (idx : ℕ) :
    t.get idx ∈ t.toList := by
  induction t generalizing idx with
  | leaf M => simp [EntryTree.get, EntryTree.toList]
  | node sz l r ihl ihr =>
    unfold EntryTree.get EntryTree.toList
    rw [List.mem_append]
    split_ifs
    · exact Or.inl (ihl _)
    · exact Or.inr (ihr _)

def autList : ℕ → List (Bool × ℕ × List ℕ)
  | 7 =>
    [(false, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]),
     (false, 1, [4, 6, 7, 9, 10, 11, 12, 13, 0, 1, 2, 3, 5, 8]),
     (false, 2, [10, 12, 13, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 0]),
     (false, 3, [2, 5, 8, 6, 7, 9, 11, 0, 10, 12, 13, 1, 3, 4]),
     (false, 4, [7, 11, 0, 12, 13, 1, 3, 4, 2, 5, 8, 6, 9, 10]),
     (false, 5, [13, 3, 4, 5, 8, 6, 9, 10, 7, 11, 0, 12, 1, 2]),
     (false, 6, [8, 9, 10, 11, 0, 12, 1, 2, 13, 3, 4, 5, 6, 7]),
     (true, 0, [8, 5, 2, 3, 13, 1, 12, 10, 0, 11, 7, 9, 6, 4]),
     (true, 1, [0, 11, 7, 9, 8, 6, 5, 2, 4, 3, 13, 1, 12, 10]),
     (true, 2, [4, 3, 13, 1, 0, 12, 11, 7, 10, 9, 8, 6, 5, 2]),
     (true, 3, [10, 9, 8, 6, 4, 5, 3, 13, 2, 1, 0, 12, 11, 7]),
     (true, 4, [2, 1, 0, 12, 10, 11, 9, 8, 7, 6, 4, 5, 3, 13]),
     (true, 5, [7, 6, 4, 5, 2, 3, 1, 0, 13, 12, 10, 11, 9, 8]),
     (true, 6, [13, 12, 10, 11, 7, 9, 6, 4, 8, 5, 2, 3, 1, 0])]
  | 8 =>
    [(false, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]),
     (false, 1, [4, 5, 7, 8, 9, 11, 12, 13, 0, 1, 2, 3, 6, 10]),
     (false, 2, [9, 11, 13, 0, 1, 3, 6, 10, 4, 5, 7, 8, 12, 2]),
     (false, 3, [1, 3, 10, 4, 5, 8, 12, 2, 9, 11, 13, 0, 6, 7]),
     (false, 4, [5, 8, 2, 9, 11, 0, 6, 7, 1, 3, 10, 4, 12, 13]),
     (false, 5, [11, 0, 7, 1, 3, 4, 12, 13, 5, 8, 2, 9, 6, 10]),
     (false, 6, [3, 4, 13, 5, 8, 9, 6, 10, 11, 0, 7, 1, 12, 2]),
     (false, 7, [8, 9, 10, 11, 0, 1, 12, 2, 3, 4, 13, 5, 6, 7]),
     (true, 0, [3, 1, 10, 0, 11, 9, 6, 13, 8, 5, 2, 4, 12, 7]),
     (true, 1, [8, 5, 2, 4, 3, 1, 12, 10, 0, 11, 7, 9, 6, 13]),
     (true, 2, [0, 11, 7, 9, 8, 5, 6, 2, 4, 3, 13, 1, 12, 10]),
     (true, 3, [4, 3, 13, 1, 0, 11, 12, 7, 9, 8, 10, 5, 6, 2]),
     (true, 4, [9, 8, 10, 5, 4, 3, 6, 13, 1, 0, 2, 11, 12, 7]),
     (true, 5, [1, 0, 2, 11, 9, 8, 12, 10, 5, 4, 7, 3, 6, 13]),
     (true, 6, [5, 4, 7, 3, 1, 0, 6, 2, 11, 9, 13, 8, 12, 10]),
     (true, 7, [11, 9, 13, 8, 5, 4, 12, 7, 3, 1, 10, 0, 6, 2])]
  | 9 =>
    [(false, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]),
     (false, 3, [0, 4, 8, 3, 7, 9, 10, 1, 11, 12, 13, 2, 5, 6]),
     (false, 6, [0, 7, 11, 3, 1, 12, 13, 4, 2, 5, 6, 8, 9, 10]),
     (true, 1, [3, 1, 10, 0, 7, 9, 8, 4, 6, 5, 2, 13, 12, 11]),
     (true, 4, [3, 4, 13, 0, 1, 12, 11, 7, 10, 9, 8, 6, 5, 2]),
     (true, 7, [3, 7, 6, 0, 4, 5, 2, 1, 13, 12, 11, 10, 9, 8])]
  | _ => []

def AutOK (L : ℕ) (a : Bool × ℕ × List ℕ) : Bool :=
  let rev := a.1
  let shift := a.2.1
  let inv := a.2.2
  decide (shift < L) && (inv.length == 14) &&
  ((List.range 14).all fun z => inv.any (· == z)) &&
  ((List.range 14).all fun w =>
    applyDihedralMask L rev shift ((targetMasks L).getD (inv.getD w 0) 0) ==
      (targetMasks L).getD w 0)

theorem autList_ok : ([7, 8, 9] : List ℕ).all (fun L => (autList L).all (AutOK L)) = true := by
  decide

def epList : List ℕ → List (List ℕ)
  | [0] => [[0]]
  | [0, 0] => [[0, 1], [1, 0]]
  | [1, 1] => [[0, 1], [1, 0]]
  | [0, 0, 0] => [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]
  | [1, 1, 0] => [[0, 1, 2], [1, 0, 2]]
  | _ => []

def EpOK (adj : List ℕ) (ep : List ℕ) : Bool :=
  (ep.length == adj.length) &&
  ((List.range adj.length).all fun i => ep.any (· == i)) &&
  ((List.range adj.length).all fun i => adj.getD (ep.getD i 0) 0 == adj.getD i 0)

theorem epList_ok :
    ([[0], [0, 0], [1, 1], [0, 0, 0], [1, 1, 0]] : List (List ℕ)).all
      (fun adj => (epList adj).all (EpOK adj)) = true := by
  decide

def combinedMasks (L : ℕ) (inv : List ℕ) (ecur : List ℕ) : List ℕ :=
  (List.range 14).map fun w =>
    let base := (targetMasks L).getD w 0
    let z := inv.getD w 0
    base + (List.range ecur.length).foldl (fun acc i =>
      if fastBit14 (ecur.getD i 0) z then acc + pow2_14 (L + i) else acc) 0

def checkExtraWitness (L : ℕ) (adj : List ℕ) (t : EntryTree) (cur : List ℕ) (w : ℕ) : Bool :=
  let k_aut := w % 16
  let ep_id := (w / 16) % 8
  let c_idx := w / 128
  let auts := autList L
  let eps := epList adj
  decide (k_aut < auts.length) && decide (ep_id < eps.length) &&
    let aut := auts.getD k_aut (false, 0, [])
    let ep := eps.getD ep_id []
    let ecur := ep.map (fun j => cur.getD j 0)
    combinedMasks L aut.2.2 ecur == t.get c_idx

theorem witness_sound {L g : ℕ} {adj : List ℕ} {t : EntryTree} {cur : List ℕ} {w : ℕ}
    (ht : ∀ M ∈ t.toList, (g, M) ∈ allEntries)
    (hchk : checkExtraWitness L adj t cur w = true) :
    ∃ aut ∈ autList L, ∃ ep ∈ epList adj, ∃ M,
      (g, M) ∈ allEntries ∧
      M = combinedMasks L aut.2.2 (ep.map (fun j => cur.getD j 0)) := by
  unfold checkExtraWitness at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hk, hep⟩, heq⟩
  refine ⟨(autList L)[w % 16], List.getElem_mem hk,
    (epList adj)[(w / 16) % 8], List.getElem_mem hep, t.get (w / 128),
    ht _ (t.get_mem_toList (w / 128)), ?_⟩
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem hep] using heq.symm

theorem mem_allEntries_of_eq_filterMap {g : ℕ} {t : EntryTree}
    (h : ((allEntries.filterMap fun p => if p.1 == g then some p.2 else none) == t.toList) = true) :
    ∀ M ∈ t.toList, (g, M) ∈ allEntries := by
  intro M hM
  rw [← beq_iff_eq.mp h, List.mem_filterMap] at hM
  rcases hM with ⟨⟨g', M'⟩, hmem, hif⟩
  split_ifs at hif with hg
  simp only [Option.some.injEq] at hif
  simp only [beq_iff_eq] at hg
  subst hg; subst hif; exact hmem

theorem mem_queryTrie_of_interCount14 {p0 : ℕ} {opts : List ℕ} {rem q : ℕ}
    (hq : q ∈ opts) (hle : interCount14 p0 q ≤ rem) :
    q ∈ queryTrie (bitsOfPws pws14 p0) (buildTrie pws14 opts) rem [] := by
  refine queryTrie_complete p0 pws14 opts rem [] hq ?_
  rw [countP_pws14_eq_interCount14]
  exact hle

def maxColDegOK (L : ℕ) (cur : List ℕ) : Bool :=
  ((List.range 14).zip (targetMasks L)).all fun vp =>
    let v := vp.1
    let base := pop14Fast vp.2
    let extra := cur.countP fun p => fastBit14 p v
    decide (base + extra ≤ 6)

theorem maxColDegOK_of_forall {L : ℕ} {cur : List ℕ} (htarg : (targetMasks L).length = 14)
    (h : ∀ v < 14, bitCount14 ((targetMasks L).getD v 0) + cur.countP (fun p => fastBit14 p v) ≤ 6) :
    maxColDegOK L cur = true := by
  unfold maxColDegOK
  rw [List.all_eq_true]
  intro vp hvp
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hvp
  have hk14 : k < 14 := by simp at hk; omega
  have hkt : k < (targetMasks L).length := by omega
  have hvp1 : vp.1 = k := by
    have := congrArg Prod.fst hget.symm
    rw [List.getElem_zip] at this
    simpa [hk14] using this
  have hvp2 : vp.2 = (targetMasks L).getD k 0 := by
    have := congrArg Prod.snd hget.symm
    rw [List.getElem_zip] at this
    simpa [List.getD_eq_getElem?_getD, hkt] using this
  simp only [decide_eq_true_eq]
  rw [hvp1, hvp2, pop14Fast_eq]
  exact h k hk14

theorem witness_of_zip_all {L g : ℕ} {adj : List ℕ} {t : EntryTree}
    (ht : ∀ M ∈ t.toList, (g, M) ∈ allEntries)
    {cands : List (List ℕ)} {wits : List ℕ}
    (hok : ((cands.length == wits.length) &&
      (cands.zip wits).all (fun pw => checkExtraWitness L adj t pw.1 pw.2)) = true)
    {cur : List ℕ} (hmem : cur ∈ cands) :
    ∃ aut ∈ autList L, ∃ ep ∈ epList adj, ∃ M,
      (g, M) ∈ allEntries ∧
      M = combinedMasks L aut.2.2 (ep.map fun j => cur.getD j 0) := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  have hkw : k < wits.length := by omega
  have hpair := hok.2 ((cands.zip wits)[k]'(by simp [hk, hkw])) (List.getElem_mem _)
  rw [List.getElem_zip, hget] at hpair
  exact witness_sound ht hpair

/-! ## Shallow-depth binary trees for `maxRecDepth`-safe kernel verification -/

inductive BTree (α : Type) : Type where
  | empty : BTree α
  | leaf (a : α) : BTree α
  | node (l r : BTree α) : BTree α
  deriving Repr, Inhabited

def BTree.beq {α : Type} [BEq α] : BTree α → BTree α → Bool
  | .empty, .empty => true
  | .leaf a, .leaf b => a == b
  | .node l1 r1, .node l2 r2 => l1.beq l2 && r1.beq r2
  | _, _ => false

theorem BTree.eq_of_beq {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {t1 t2 : BTree α}, t1.beq t2 = true → t1 = t2
  | .empty, .empty, _ => rfl
  | .leaf a, .leaf b, h => by simp only [BTree.beq, beq_iff_eq] at h; subst h; rfl
  | .node l1 r1, .node l2 r2, h => by
    simp only [BTree.beq, Bool.and_eq_true] at h
    rw [eq_of_beq h.1, eq_of_beq h.2]
  | .empty, .leaf _, h | .empty, .node _ _, h
  | .leaf _, .empty, h | .leaf _, .node _ _, h
  | .node _ _, .empty, h | .node _ _, .leaf _, h => by cases h

def BTree.mkNode {α : Type} : BTree α → BTree α → BTree α
  | .empty, .empty => .empty
  | .empty, r => r
  | l, .empty => l
  | l, r => .node l r

def BTree.Mem {α : Type} (x : α) : BTree α → Prop
  | .empty => False
  | .leaf a => x = a
  | .node l r => l.Mem x ∨ r.Mem x

theorem BTree.mem_mkNode {α : Type} {x : α} {l r : BTree α}
    (h : l.Mem x ∨ r.Mem x) : (BTree.mkNode l r).Mem x := by
  cases l <;> cases r <;> simp only [BTree.mkNode, BTree.Mem] at h ⊢ <;> tauto

def BTree.filter {α : Type} (p : α → Bool) : BTree α → BTree α
  | .empty => .empty
  | .leaf a => if p a then .leaf a else .empty
  | .node l r => BTree.mkNode (l.filter p) (r.filter p)

theorem BTree.mem_filter {α : Type} {p : α → Bool} {t : BTree α} {x : α}
    (hx : t.Mem x) (hp : p x = true) : (t.filter p).Mem x := by
  induction t with
  | empty => exact hx
  | leaf a =>
    simp only [BTree.Mem] at hx; subst hx
    simp [BTree.filter, hp, BTree.Mem]
  | node l r ihl ihr =>
    simp only [BTree.Mem] at hx
    rcases hx with hl | hr
    · exact BTree.mem_mkNode (Or.inl (ihl hl))
    · exact BTree.mem_mkNode (Or.inr (ihr hr))

def BTree.flatMap {α β : Type} (f : α → BTree β) : BTree α → BTree β
  | .empty => .empty
  | .leaf a => f a
  | .node l r => BTree.mkNode (l.flatMap f) (r.flatMap f)

theorem BTree.mem_flatMap {α β : Type} {f : α → BTree β} {t : BTree α} {a : α} {b : β}
    (ha : t.Mem a) (hb : (f a).Mem b) : (t.flatMap f).Mem b := by
  induction t with
  | empty => exact ha
  | leaf x => simp only [BTree.Mem] at ha; subst ha; exact hb
  | node l r ihl ihr =>
    simp only [BTree.Mem] at ha
    rcases ha with hl | hr
    · exact BTree.mem_mkNode (Or.inl (ihl hl))
    · exact BTree.mem_mkNode (Or.inr (ihr hr))

def BTree.zipAll {α β : Type} (f : α → β → Bool) : BTree α → BTree β → Bool
  | .empty, .empty => true
  | .leaf a, .leaf b => f a b
  | .node l1 r1, .node l2 r2 => l1.zipAll f l2 && r1.zipAll f r2
  | _, _ => false

theorem BTree.zipAll_sound {α β : Type} {f : α → β → Bool} {t1 : BTree α} {t2 : BTree β}
    (hok : t1.zipAll f t2 = true) {a : α} (hm : t1.Mem a) : ∃ b, f a b = true := by
  induction t1 generalizing t2 with
  | empty => exact hm.elim
  | leaf x =>
    simp only [BTree.Mem] at hm; subst hm
    cases t2 with
    | leaf b => exact ⟨b, hok⟩
    | empty | node _ _ => cases hok
  | node l1 r1 ihl ihr =>
    cases t2 with
    | node l2 r2 =>
      simp only [BTree.zipAll, Bool.and_eq_true] at hok
      simp only [BTree.Mem] at hm
      rcases hm with hl | hr
      · exact ihl hok.1 hl
      · exact ihr hok.2 hr
    | empty | leaf _ => cases hok

def bbTree (maxK minK minDiff : ℕ) : List BbStep → ℕ → ℕ → List ℕ → BTree ℕ
  | [], p, k, inter =>
    if decide (k ≤ maxK) && decide (minK ≤ k) && inter.all (fun i => decide (minDiff ≤ k - i)) then
      .leaf p
    else .empty
  | st :: rest, p, k, inter =>
    let remLen := rest.length + 1
    let ok := decide (k ≤ maxK) && decide (minK ≤ k + remLen) &&
      (inter.zip st.remOut).all (fun ir => decide (minDiff ≤ (k - ir.1) + ir.2))
    if !ok then .empty
    else
      let inter1 := (inter.zip st.colBits).map (fun ic => ic.1 + ic.2)
      BTree.mkNode
        (bbTree maxK minK minDiff rest (p + st.pow) (k + 1) inter1)
        (bbTree maxK minK minDiff rest p k inter)

private theorem bbDfs_mem_bbTree (maxK minK minDiff : ℕ) :
    ∀ (steps : List BbStep) (p k : ℕ) (inter acc : List ℕ) {x : ℕ},
      x ∈ bbDfs maxK minK minDiff steps p k inter acc →
      (bbTree maxK minK minDiff steps p k inter).Mem x ∨ x ∈ acc := by
  intro steps
  induction steps with
  | nil =>
    intro p k inter acc x hx
    unfold bbDfs at hx
    unfold bbTree
    split_ifs at hx ⊢
    · rcases List.mem_cons.mp hx with rfl | hacc
      · exact Or.inl rfl
      · exact Or.inr hacc
    · exact Or.inr hx
  | cons st rest ih =>
    intro p k inter acc x hx
    unfold bbDfs at hx; dsimp only at hx
    unfold bbTree; dsimp only
    split_ifs at hx ⊢
    · exact Or.inr hx
    · rcases ih p k inter _ hx with hr | hacc1
      · exact Or.inl (BTree.mem_mkNode (Or.inr hr))
      · rcases ih (p + st.pow) (k + 1) _ acc hacc1 with hl | hacc0
        · exact Or.inl (BTree.mem_mkNode (Or.inl hl))
        · exact Or.inr hacc0

theorem mem_bbTree_of_valid (maxK minK minDiff : ℕ) (cols : List ℕ) (m : ℕ)
    (hm : m < 2 ^ 14) (hk_hi : bitCount14 m ≤ maxK) (hk_lo : minK ≤ bitCount14 m)
    (hdiff : ∀ c ∈ cols, minDiff ≤ bitCount14 m - interCount14 m c) :
    (bbTree maxK minK minDiff (mkBbSteps cols) 0 0 (List.replicate cols.length 0)).Mem m := by
  have hmem := mem_bbDfs_of_valid maxK minK minDiff cols m hm hk_hi hk_lo hdiff
  rcases bbDfs_mem_bbTree maxK minK minDiff (mkBbSteps cols) 0 0 (List.replicate cols.length 0) [] hmem with h | h
  · exact h
  · simp at h

theorem mem_bbTree_of_valid' {L : ℕ} (maxK minK minDiff : ℕ) (cols : List ℕ) (hlen : cols.length = L)
    (m : ℕ) (hm : m < 2 ^ 14) (hk_hi : bitCount14 m ≤ maxK) (hk_lo : minK ≤ bitCount14 m)
    (hdiff : ∀ c ∈ cols, minDiff ≤ bitCount14 m - interCount14 m c) :
    (bbTree maxK minK minDiff (mkBbSteps cols) 0 0 (List.replicate L 0)).Mem m := by
  rw [← hlen]
  exact mem_bbTree_of_valid maxK minK minDiff cols m hm hk_hi hk_lo hdiff

inductive BTreeTrie : Type where
  | empty : BTreeTrie
  | leafTree (ps : BTree ℕ) : BTreeTrie
  | node (t0 t1 : BTreeTrie) : BTreeTrie
  deriving Repr, Inhabited

def BTreeTrie.beq : BTreeTrie → BTreeTrie → Bool
  | .empty, .empty => true
  | .leafTree ps1, .leafTree ps2 => ps1.beq ps2
  | .node l1 r1, .node l2 r2 => l1.beq l2 && r1.beq r2
  | _, _ => false

theorem BTreeTrie.eq_of_beq : ∀ {t1 t2 : BTreeTrie}, t1.beq t2 = true → t1 = t2
  | .empty, .empty, _ => rfl
  | .leafTree ps1, .leafTree ps2, h => by simp only [BTreeTrie.beq] at h; rw [BTree.eq_of_beq h]
  | .node l1 r1, .node l2 r2, h => by
    simp only [BTreeTrie.beq, Bool.and_eq_true] at h
    rw [eq_of_beq h.1, eq_of_beq h.2]
  | .empty, .leafTree _, h | .empty, .node _ _, h
  | .leafTree _, .empty, h | .leafTree _, .node _ _, h
  | .node _ _, .empty, h | .node _ _, .leafTree _, h => by cases h

def buildTrieBT : List ℕ → BTree ℕ → BTreeTrie
  | _, .empty => .empty
  | [], ps => .leafTree ps
  | pw :: pws, ps =>
    .node (buildTrieBT pws (ps.filter fun p => (p / pw) % 2 == 0))
          (buildTrieBT pws (ps.filter fun p => (p / pw) % 2 == 1))

def queryTrieBT : List Bool → BTreeTrie → ℕ → BTree ℕ
  | _, .empty, _ => .empty
  | _, .leafTree ps, _ => ps
  | [], _, _ => .empty
  | b0 :: bs, .node t0 t1, rem =>
    let tr0 := queryTrieBT bs t0 rem
    if !b0 then BTree.mkNode tr0 (queryTrieBT bs t1 rem)
    else if rem == 0 then tr0
    else BTree.mkNode tr0 (queryTrieBT bs t1 (rem - 1))

theorem queryTrieBT_complete (p0 : ℕ) :
    ∀ (pws : List ℕ) (ps : BTree ℕ) (rem : ℕ) {q : ℕ},
      ps.Mem q →
      pws.countP (fun pw => ((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) ≤ rem →
      (queryTrieBT (bitsOfPws pws p0) (buildTrieBT pws ps) rem).Mem q := by
  intro pws
  induction pws with
  | nil =>
    intro ps rem q hq _
    cases ps with
    | empty => exact hq.elim
    | leaf a => exact hq
    | node l r => exact hq
  | cons pw pws ih =>
    intro ps rem q hq hcnt
    cases ps with
    | empty => exact hq.elim
    | leaf a =>
      simp only [bitsOfPws, List.map_cons, buildTrieBT, queryTrieBT]
      rw [List.countP_cons] at hcnt
      by_cases hqb : ((q / pw) % 2 == 1) = true
      · have hq1 := BTree.mem_filter (p := fun p => (p / pw) % 2 == 1) hq hqb
        by_cases hp0 : ((p0 / pw) % 2 == 1) = true
        · have hcond : (((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) = true := by simp [hp0, hqb]
          simp only [hcond, ↓reduceIte] at hcnt
          have hrem0 : ¬((rem == 0) = true) := by simp; omega
          have hne : ¬((!((p0 / pw) % 2 == 1)) = true) := by simp [hp0]
          rw [if_neg hne, if_neg hrem0]
          exact BTree.mem_mkNode (Or.inr (ih _ (rem - 1) hq1 (by omega)))
        · have hcond : (((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) = false := by simp [hp0]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcnt
          rw [if_pos (by simp [hp0])]
          exact BTree.mem_mkNode (Or.inr (ih _ rem hq1 hcnt))
      · have hqb0 : ((q / pw) % 2 == 0) = true := by
          have h2 := Nat.mod_two_eq_zero_or_one (q / pw)
          rcases h2 with h | h <;> simp_all
        have hq0 := BTree.mem_filter (p := fun p => (p / pw) % 2 == 0) hq hqb0
        have hcond : (((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) = false := by simp [hqb]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcnt
        have hmem0 := ih _ rem hq0 hcnt
        split_ifs
        · exact BTree.mem_mkNode (Or.inl hmem0)
        · exact hmem0
        · exact BTree.mem_mkNode (Or.inl hmem0)
    | node l r =>
      simp only [bitsOfPws, List.map_cons, buildTrieBT, queryTrieBT]
      rw [List.countP_cons] at hcnt
      by_cases hqb : ((q / pw) % 2 == 1) = true
      · have hq1 := BTree.mem_filter (p := fun p => (p / pw) % 2 == 1) hq hqb
        by_cases hp0 : ((p0 / pw) % 2 == 1) = true
        · have hcond : (((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) = true := by simp [hp0, hqb]
          simp only [hcond, ↓reduceIte] at hcnt
          have hrem0 : ¬((rem == 0) = true) := by simp; omega
          have hne : ¬((!((p0 / pw) % 2 == 1)) = true) := by simp [hp0]
          rw [if_neg hne, if_neg hrem0]
          exact BTree.mem_mkNode (Or.inr (ih _ (rem - 1) hq1 (by omega)))
        · have hcond : (((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) = false := by simp [hp0]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcnt
          rw [if_pos (by simp [hp0])]
          exact BTree.mem_mkNode (Or.inr (ih _ rem hq1 hcnt))
      · have hqb0 : ((q / pw) % 2 == 0) = true := by
          have h2 := Nat.mod_two_eq_zero_or_one (q / pw)
          rcases h2 with h | h <;> simp_all
        have hq0 := BTree.mem_filter (p := fun p => (p / pw) % 2 == 0) hq hqb0
        have hcond : (((p0 / pw) % 2 == 1) && ((q / pw) % 2 == 1)) = false := by simp [hqb]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcnt
        have hmem0 := ih _ rem hq0 hcnt
        split_ifs
        · exact BTree.mem_mkNode (Or.inl hmem0)
        · exact hmem0
        · exact BTree.mem_mkNode (Or.inl hmem0)

theorem mem_queryTrieBT_of_interCount14 {p0 : ℕ} {opts : BTree ℕ} {rem q : ℕ}
    (hq : opts.Mem q) (hle : interCount14 p0 q ≤ rem) :
    (queryTrieBT (bitsOfPws pws14 p0) (buildTrieBT pws14 opts) rem).Mem q := by
  refine queryTrieBT_complete p0 pws14 opts rem hq ?_
  rw [countP_pws14_eq_interCount14]
  exact hle

def EntryTree.allOK (p : List ℕ → Bool) : EntryTree → Bool
  | .leaf M => p M
  | .node _ l r => l.allOK p && r.allOK p

theorem EntryTree.mem_of_allOK {p : List ℕ → Bool} {t : EntryTree}
    (h : t.allOK p = true) : ∀ M ∈ t.toList, p M = true := by
  induction t with
  | leaf M0 =>
    intro M hM
    simp only [EntryTree.toList, List.mem_singleton] at hM
    subst hM; exact h
  | node sz l r ihl ihr =>
    intro M hM
    simp only [EntryTree.allOK, Bool.and_eq_true] at h
    simp only [EntryTree.toList, List.mem_append] at hM
    rcases hM with hl | hr
    · exact ihl h.1 M hl
    · exact ihr h.2 M hr

def allChunkLists : List (List (ℕ × List ℕ)) :=
  [Chunk00.entries, Chunk01.entries, Chunk02.entries, Chunk03.entries,
   Chunk04.entries, Chunk05.entries, Chunk06.entries, Chunk07.entries, Chunk08.entries]

def inAllEntriesBool (g : ℕ) (M : List ℕ) : Bool :=
  allChunkLists.any (fun ch => ch.any fun p => (p.1 == g) && (p.2 == M))

theorem mem_allEntries_of_inAllEntriesBool {g : ℕ} {M : List ℕ}
    (h : inAllEntriesBool g M = true) : (g, M) ∈ allEntries := by
  unfold inAllEntriesBool allChunkLists at h
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  unfold allEntries
  simp only [List.append_assoc, List.mem_append]
  rcases h with ⟨⟨_, _⟩, hm, rfl, rfl⟩ | ⟨⟨_, _⟩, hm, rfl, rfl⟩ |
      ⟨⟨_, _⟩, hm, rfl, rfl⟩ | ⟨⟨_, _⟩, hm, rfl, rfl⟩ |
      ⟨⟨_, _⟩, hm, rfl, rfl⟩ | ⟨⟨_, _⟩, hm, rfl, rfl⟩ |
      ⟨⟨_, _⟩, hm, rfl, rfl⟩ | ⟨⟨_, _⟩, hm, rfl, rfl⟩ |
      ⟨⟨_, _⟩, hm, rfl, rfl⟩ <;> tauto

theorem mem_allEntries_of_entryTree_allOK {g : ℕ} {t : EntryTree}
    (h : t.allOK (inAllEntriesBool g) = true) : ∀ M ∈ t.toList, (g, M) ∈ allEntries :=
  fun M hM => mem_allEntries_of_inAllEntriesBool (EntryTree.mem_of_allOK h M hM)

theorem witness_of_zipAll_tree {L g : ℕ} {adj : List ℕ} {t : EntryTree}
    (ht : ∀ M ∈ t.toList, (g, M) ∈ allEntries)
    {cands : BTree (List ℕ)} {wits : BTree ℕ}
    (hok : cands.zipAll (checkExtraWitness L adj t) wits = true)
    {cur : List ℕ} (hmem : cands.Mem cur) :
    ∃ aut ∈ autList L, ∃ ep ∈ epList adj, ∃ M,
      (g, M) ∈ allEntries ∧
      M = combinedMasks L aut.2.2 (ep.map fun j => cur.getD j 0) := by
  obtain ⟨w, hw⟩ := BTree.zipAll_sound hok hmem
  exact witness_sound ht hw

#print axioms mem_bbDfs_of_valid
#print axioms mem_bbTree_of_valid
#print axioms queryTrie_complete
#print axioms queryTrieBT_complete
#print axioms witness_sound
#print axioms maxColDegOK_of_forall
#print axioms witness_of_zip_all
#print axioms witness_of_zipAll_tree
#print axioms mem_allEntries_of_entryTree_allOK

end LeapsInBounds.Proofs.Deg10ExtraCover
