module

public import LeapsInBounds.Proofs.OneLow112.Tree

@[expose] public section

namespace LeapsInBounds.Proofs.OneLow112

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyOneLow112

/-! ## Stage A: Complete row-by-row `D₈` pair-deficit enumerator with 4-subset pruning -/

def chooseRow : List ℕ → ℕ → List (List ℕ)
  | [], s => if s == 0 then [[]] else []
  | b :: bs, s =>
      (List.range (min b s + 1)).flatMap fun x =>
        (chooseRow bs (s - x)).map (x :: ·)

theorem mem_chooseRow {bs xs : List ℕ} {s : ℕ}
    (hlen : xs.length = bs.length)
    (hle : ∀ i, i < bs.length → xs.getD i 0 ≤ bs.getD i 0)
    (hsum : xs.sum = s) : xs ∈ chooseRow bs s := by
  induction bs generalizing xs s with
  | nil =>
      cases xs with
      | nil => simp [chooseRow, hsum.symm]
      | cons => simp at hlen
  | cons b bs ih =>
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
          simp only [List.length_cons] at hlen
          have hx_le : x ≤ b := by simpa using hle 0 (by simp)
          have hx_sum : x ≤ s := by rw [← hsum]; simp [List.sum_cons]
          simp only [chooseRow, List.mem_flatMap, List.mem_range, List.mem_map]
          refine ⟨x, by omega, xs, ih (by omega) ?_ (by rw [← hsum]; simp [List.sum_cons]), rfl⟩
          intro i hi
          simpa using hle (i + 1) (by simp [hi])

def rowOffset : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | 2 => 13
  | 3 => 18
  | 4 => 22
  | 5 => 25
  | 6 => 27
  | _ => 28

def rowSlice (row : ℕ) (d : List ℕ) : List ℕ :=
  (d.drop (rowOffset row)).take (7 - row)

def r0s : List (List ℕ) :=
  chooseRow [1, 2, 3, 3, 3, 2, 1] 3

def quad4PrefixOK (prefixLen : ℕ) (pref : List ℕ) (wMask : ℕ) : Bool :=
  let dSum := ((List.range prefixLen).map fun k =>
    let p := pairs8.getD k (0, 0)
    if wMask.testBit p.1 && wMask.testBit p.2 then pref.getD k 0 else 0).sum
  let cSum := ((List.finRange 28).map fun k =>
    let p := pairs8.getD k.val (0, 0)
    if wMask.testBit p.1 && wMask.testBit p.2 then cap8.getD k.val 0 else 0).sum
  decide (dSum + 8 ≤ cSum)

theorem quad4PrefixOK_of_valid {d : List ℕ} (_hd : d.length = 28)
    {wMask : ℕ} (hw : quad4SubOK d wMask = true)
    {L : ℕ} (hL : L ≤ 28) :
    quad4PrefixOK L (d.take L) wMask = true := by
  unfold quad4SubOK at hw
  unfold quad4PrefixOK
  simp only [decide_eq_true_eq] at hw ⊢
  have hle_sum :
      ((List.range L).map fun k =>
        let p := pairs8.getD k (0, 0)
        if wMask.testBit p.1 && wMask.testBit p.2 then (d.take L).getD k 0 else 0).sum ≤
      ((List.finRange 28).map fun k =>
        let p := pairs8.getD k.val (0, 0)
        if wMask.testBit p.1 && wMask.testBit p.2 then d.getD k.val 0 else 0).sum := by
    have hsplit : (List.finRange 28).map (fun k =>
        let p := pairs8.getD k.val (0, 0)
        if wMask.testBit p.1 && wMask.testBit p.2 then d.getD k.val 0 else 0) =
      (List.range 28).map (fun k =>
        let p := pairs8.getD k (0, 0)
        if wMask.testBit p.1 && wMask.testBit p.2 then d.getD k 0 else 0) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [hsplit]
    have htake : List.range 28 = List.range L ++ (List.range (28 - L)).map (L + ·) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp only [List.getElem_range]
        by_cases hil : i < L
        · rw [List.getElem_append_left (by simp [hil])]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_range, List.getElem_map, List.getElem_range]
          omega
    rw [htake, List.map_append, List.sum_append]
    have hpref_eq : ((List.range L).map fun k =>
        let p := pairs8.getD k (0, 0)
        if wMask.testBit p.1 && wMask.testBit p.2 then (d.take L).getD k 0 else 0) =
      ((List.range L).map fun k =>
        let p := pairs8.getD k (0, 0)
        if wMask.testBit p.1 && wMask.testBit p.2 then d.getD k 0 else 0) := by
      refine List.map_congr_left fun k hk => ?_
      have hkL : k < L := List.mem_range.mp hk
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hkL]
    rw [hpref_eq]
    omega
  exact le_trans (Nat.add_le_add_right hle_sum 8) hw

def w4Stage (row : ℕ) : List ℕ :=
  w4Masks.filter fun w =>
    (List.finRange 28).all fun k =>
      let p := pairs8.getD k.val (0, 0)
      if w.testBit p.1 && w.testBit p.2 then decide (k.val < rowOffset (row + 1)) else true

def prefColSum (pref : List ℕ) (row j : ℕ) : ℕ :=
  ((List.range (rowOffset row)).map fun k =>
    let p := pairs8.getD k (0, 0)
    if p.2 == j then pref.getD k 0 else 0).sum

def rowBounds (pref : List ℕ) (row : ℕ) : List ℕ :=
  (List.range (7 - row)).map fun idx =>
    let j := row + 1 + idx
    let k := rowOffset row + idx
    min (cap8.getD k 0) (3 - prefColSum pref row j)

def stepRow (row : ℕ) (pref : List ℕ) : List (List ℕ) :=
  let need := 3 - prefColSum pref row row
  (chooseRow (rowBounds pref row) need).filterMap fun r =>
    let pref' := pref ++ r
    if (w4Stage row).all (quad4PrefixOK (rowOffset (row + 1)) pref') then some pref' else none

def deficitsFromR0 (r0 : List ℕ) : List (List ℕ) :=
  let s1 := stepRow 1 r0
  let s2 := s1.flatMap (stepRow 2)
  let s3 := s2.flatMap (stepRow 3)
  let s4 := s3.flatMap (stepRow 4)
  let s5 := s4.flatMap (stepRow 5)
  let s6 := s5.flatMap (stepRow 6)
  s6.filter fun d => (prefColSum d 7 7 == 3) && isLexMinD8 d

def incident (j : ℕ) := (List.range 28).filter fun k =>
  let p := pairs8.getD k (0, 0)
  p.1 == j || p.2 == j

def column (r j : ℕ) := (List.range (rowOffset r)).filter fun k =>
  (pairs8.getD k (0, 0)).2 == j

theorem incident_split : ∀ r : Fin 7, incident r.val =
    column r.val r.val ++ (List.range (7 - r.val)).map (rowOffset r.val + ·) := by decide

theorem column_split : ∀ (r : Fin 7) (i : Fin (7 - r.val)),
    let j := r.val + 1 + i.val
    let c := column r.val j
    incident j = c ++ (rowOffset r.val + i.val) :: (incident j).drop (c.length + 1) := by decide

def weight (d ks : List ℕ) := (ks.map fun k => d.getD k 0).sum

theorem weight_filter (d ks : List ℕ) (p : ℕ → Bool) :
    weight d (ks.filter p) = (ks.map fun k => if p k then d.getD k 0 else 0).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    unfold weight at *
    cases h : p k <;> simp [h] <;> simpa using ih

theorem prefix_weight (d : List ℕ) (r j : ℕ) :
    prefColSum (d.take (rowOffset r)) r j = weight d (column r j) := by
  unfold column prefColSum
  rw [weight_filter]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (List.mem_range.mp hk)]

theorem slice_weight {d : List ℕ} (hd : d.length = 28) (r : Fin 7) :
    rowSlice r.val d = ((List.range (7 - r.val)).map (rowOffset r.val + ·)).map
      (fun k => d.getD k 0) := by
  have off := (show ∀ r : Fin 7, rowOffset r.val + (7 - r.val) ≤ 28 by decide) r
  unfold rowSlice
  apply List.ext_getElem
  · simp [hd]; omega
  · intro i h h'
    simp only [List.length_map, List.length_range] at h'
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : rowOffset r.val + i < d.length)]

theorem incident_weight {d : List ℕ} (h : validDeficit28 d = true) (i : Fin 8) :
    weight d (incident i.val) = 3 := by
  unfold validDeficit28 at h
  simp only [Bool.and_eq_true] at h
  have hi := beq_iff_eq.mp (List.all_eq_true.mp h.1.2 i (List.mem_finRange i))
  unfold incident
  rw [weight_filter, ← hi]
  congr 1
private theorem pair_at_offset_prop :
    (List.finRange 7).all (fun row =>
      (List.finRange (7 - row.val)).all fun idx =>
        let k := rowOffset row.val + idx.val
        let j := row.val + 1 + idx.val
        decide (k < 28) && decide (j < 8) && (pairs8.getD k (0, 0) == (row.val, j))) = true := by
  decide
theorem choose_slice {d : List ℕ} (hd : d.length = 28) (hv : validDeficit28 d = true)
    (r : Fin 7) :
    rowSlice r.val d ∈ chooseRow (rowBounds (d.take (rowOffset r.val)) r.val)
        (3 - prefColSum (d.take (rowOffset r.val)) r.val r.val) := by
  apply mem_chooseRow
  · rw [slice_weight hd r]; simp [rowBounds]
  · intro i hi
    simp only [rowBounds, List.length_map, List.length_range] at hi
    let fi : Fin (7-r.val) := ⟨i, hi⟩
    have h := List.all_eq_true.mp (List.all_eq_true.mp pair_at_offset_prop r (List.mem_finRange r))
      fi (List.mem_finRange fi)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    let j := r.val + 1 + i
    let k : Fin 28 := ⟨rowOffset r.val + i, h.1.1⟩
    have hj := incident_weight hv ⟨j, h.1.2⟩
    change weight d (incident j) = 3 at hj
    have sp := column_split r fi
    change incident j = column r.val j ++ k.val :: _ at sp
    rw [sp, weight, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hj
    unfold validDeficit28 at hv
    simp only [Bool.and_eq_true] at hv
    have cap := of_decide_eq_true (List.all_eq_true.mp hv.1.1.2 k (List.mem_finRange k))
    rw [slice_weight hd r]
    have get : (rowBounds (d.take (rowOffset r.val)) r.val).getD i 0 =
        min (cap8.getD k.val 0) (3 - prefColSum (d.take (rowOffset r.val)) r.val j) := by
      simp [rowBounds, List.getD_eq_getElem?_getD, hi, k, j]
    rw [get, prefix_weight]
    have get' : (((List.range (7 - r.val)).map (rowOffset r.val + ·)).map
        (fun z => d.getD z 0)).getD i 0 = d.getD k.val 0 := by
      simp [List.getD_eq_getElem?_getD, hi, k]
    rw [get']
    exact le_min cap (by unfold weight; omega)
  · have hs := incident_weight hv ⟨r.val, by omega⟩
    change weight d (incident r.val) = 3 at hs
    rw [incident_split, weight, List.map_append, List.sum_append] at hs
    rw [slice_weight hd r, prefix_weight, weight]
    omega
theorem mem_stepRow_of_valid {d : List ℕ} (hd : d.length = 28)
    (hv : validDeficit28 d = true) (r : Fin 7) :
    d.take (rowOffset (r.val+1)) ∈ stepRow r.val (d.take (rowOffset r.val)) := by
  unfold stepRow
  rw [List.mem_filterMap]
  refine ⟨_, choose_slice hd hv r, ?_⟩
  have off := (show ∀ r : Fin 7, rowOffset r.val + (7-r.val) = rowOffset (r.val+1) by decide) r
  have bound := (show ∀ r : Fin 7, rowOffset (r.val+1) ≤ 28 by decide) r
  have he : d.take (rowOffset r.val) ++ rowSlice r.val d = d.take (rowOffset (r.val+1)) := by
    unfold rowSlice
    rw [← off, List.take_add]
  rw [he]
  unfold validDeficit28 at hv
  simp only [Bool.and_eq_true] at hv
  have hw := hv.2
  have good : (w4Stage r.val).all (quad4PrefixOK (rowOffset (r.val+1))
      (d.take (rowOffset (r.val+1)))) = true :=
    List.all_eq_true.mpr fun w m => quad4PrefixOK_of_valid hd
      (List.all_eq_true.mp hw w (List.mem_filter.mp m).1) bound
  simp [good]

theorem mem_deficitsFromR0 {d : List ℕ}
    (hvalid : validDeficit28 d = true) (hlex : isLexMinD8 d = true) :
    d.take 7 ∈ r0s ∧ d ∈ deficitsFromR0 (d.take 7) := by
  have hdlen : d.length = 28 := by
    unfold validDeficit28 at hvalid
    simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
    exact hvalid.1.1.1
  have hr0_mem : d.take 7 ∈ r0s := by
    simpa [rowSlice, rowOffset, show rowBounds [] 0 = [1,2,3,3,3,2,1] by decide,
      show prefColSum [] 0 0 = 0 by decide, r0s] using choose_slice hdlen hvalid 0
  have last : prefColSum d 7 7 = 3 := by
    have e := prefix_weight d 7 7
    rw [show rowOffset 7 = 28 by decide, List.take_of_length_le (by omega),
        show column 7 7 = incident 7 by decide] at e
    exact e.trans (incident_weight hvalid 7)

  refine ⟨hr0_mem, ?_⟩
  have h1 : d.take 13 ∈ stepRow 1 (d.take 7) := by
    simpa [rowOffset] using mem_stepRow_of_valid hdlen hvalid ⟨1, by omega⟩
  have h2 : d.take 18 ∈ stepRow 2 (d.take 13) := by
    simpa [rowOffset] using mem_stepRow_of_valid hdlen hvalid ⟨2, by omega⟩
  have h3 : d.take 22 ∈ stepRow 3 (d.take 18) := by
    simpa [rowOffset] using mem_stepRow_of_valid hdlen hvalid ⟨3, by omega⟩
  have h4 : d.take 25 ∈ stepRow 4 (d.take 22) := by
    simpa [rowOffset] using mem_stepRow_of_valid hdlen hvalid ⟨4, by omega⟩
  have h5 : d.take 27 ∈ stepRow 5 (d.take 25) := by
    simpa [rowOffset] using mem_stepRow_of_valid hdlen hvalid ⟨5, by omega⟩
  have h6 : d.take 28 ∈ stepRow 6 (d.take 27) := by
    simpa [rowOffset] using mem_stepRow_of_valid hdlen hvalid ⟨6, by omega⟩
  have hd28 : d.take 28 = d := List.take_of_length_le (by omega)
  rw [hd28] at h6
  unfold deficitsFromR0
  rw [List.mem_filter]
  refine ⟨?_, by simp [last, hlex]⟩
  simp only [List.mem_flatMap]
  exact ⟨d.take 27, ⟨d.take 25, ⟨d.take 22, ⟨d.take 18, ⟨d.take 13, h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
#print axioms mem_deficitsFromR0
end LeapsInBounds.Proofs.OneLow112
