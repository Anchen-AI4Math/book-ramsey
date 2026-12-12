module

public import LeapsInBounds.Proofs.OneLow112.Tree

@[expose] public section

namespace LeapsInBounds.Proofs.OneLow112

open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyOneLow112

open LeapsInBounds.Proofs.WeightedEdgeCover
private theorem filtered_count (x : ℕ) (p : ℕ → Bool) (l : List ℕ) :
    (l.filter p).count x = if p x then l.count x else 0 := by
  split
  · exact List.count_filter (by assumption)
  · exact List.count_eq_zero_of_not_mem (fun h => by have := (List.mem_filter.mp h).2; contradiction)
private theorem permMasks16_perm {ms₁ ms₂ : List ℕ} (s : Bool) (rot : ℕ) (h : ms₁.Perm ms₂) :
    permMasks16 s rot ms₁ = permMasks16 s rot ms₂ := by
  unfold permMasks16
  have hperm : ((ms₁.map (permMask8 s rot)).mergeSort (· ≤ ·)).Perm
      ((ms₂.map (permMask8 s rot)).mergeSort (· ≤ ·)) :=
    (List.mergeSort_perm _ _).trans ((h.map _).trans (List.mergeSort_perm _ _).symm)
  exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
    (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _)

theorem canonMask16_perm {ms₁ ms₂ : List ℕ} (h : ms₁.Perm ms₂) :
    canonMask16 ms₁ = canonMask16 ms₂ := by
  unfold canonMask16
  have heq : ∀ sr : Bool × Fin 8, permMasks16 sr.1 sr.2.val ms₁ = permMasks16 sr.1 sr.2.val ms₂ :=
    fun sr => permMasks16_perm sr.1 sr.2.val h
  simp only [permMasks16_perm true 0 h]
  congr 1
  ext best sr
  rw [heq sr]

def T56 : List ℕ :=
  (List.range 256).filter fun m => bitCount 8 m == 3

def hasPair (p m : ℕ) : Bool :=
  let pr := pairs8.getD p (0, 0)
  m.testBit pr.1 && m.testBit pr.2

def maskCols (m : ℕ) : List ℕ :=
  (List.range 28).filter fun p => hasPair p m

def byPair56 (p : ℕ) : List ℕ :=
  T56.filter (hasPair p)

def maxMult (r : List ℕ) (m : ℕ) : ℕ :=
  (maskCols m).foldl (fun acc q => min acc (r.getD q 0)) 16

def subMult (r : List ℕ) (m c : ℕ) : List ℕ :=
  let cols := maskCols m
  (List.range 28).map fun q =>
    if cols.any (· == q) then r.getD q 0 - c else r.getD q 0

def chooseWithCap (ts : List ℕ) (r : List ℕ) (need : ℕ) : List (List ℕ × List ℕ) :=
  if need == 0 then [([], r)]
  else
    match ts with
    | [] => []
    | m :: rest =>
        let mx := min need (maxMult r m)
        (List.range (mx + 1)).flatMap fun c =>
          let r2 := if c == 0 then r else subMult r m c
          let pref := List.replicate c m
          (chooseWithCap rest r2 (need - c)).map fun (tl, r3) => (pref ++ tl, r3)

def pickBestPair (r : List ℕ) : Option (ℕ × ℕ × List ℕ) :=
  (List.range 28).foldl (fun best p =>
    let n := r.getD p 0
    if n == 0 then best
    else
      let ts := (byPair56 p).filter fun m => 0 < maxMult r m
      match best with
      | none => some (p, n, ts)
      | some (_, bn, bts) =>
          if ts.length < bts.length || (ts.length == bts.length && bn < n) then some (p, n, ts) else best)
    none

def decompDfs : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | fuel + 1, r =>
      if r.all (· == 0) then [[]]
      else
        match pickBestPair r with
        | none => []
        | some (_, need, ts) =>
            (chooseWithCap ts r need).flatMap fun (tt, r2) =>
              (decompDfs fuel r2).map (tt ++ ·)

def rOf (d : List ℕ) : List ℕ :=
  (List.finRange 28).map fun k => cap8.getD k.val 0 - d.getD k.val 0

private theorem pickBestPair_spec {r : List ℕ} {p need : ℕ} {ts : List ℕ}
    (h : pickBestPair r = some (p, need, ts)) :
    p < 28 ∧ 0 < r.getD p 0 ∧ need = r.getD p 0 ∧
    ts = (byPair56 p).filter (fun m => decide (0 < maxMult r m)) := by
  have hfold : ∀ (ps : List ℕ) (init : Option (ℕ × ℕ × List ℕ)),
      (∀ p0 n0 ts0, init = some (p0, n0, ts0) →
        p0 < 28 ∧ 0 < r.getD p0 0 ∧ n0 = r.getD p0 0 ∧
        ts0 = (byPair56 p0).filter (fun m => decide (0 < maxMult r m))) →
      (∀ q ∈ ps, q < 28) →
      ∀ p' n' ts',
        ps.foldl (fun best q =>
          let n := r.getD q 0
          if n == 0 then best
          else
            let tsq := (byPair56 q).filter fun m => 0 < maxMult r m
            match best with
            | none => some (q, n, tsq)
            | some (_, bn, bts) =>
                if tsq.length < bts.length || (tsq.length == bts.length && bn < n) then some (q, n, tsq) else best) init =
          some (p', n', ts') →
        p' < 28 ∧ 0 < r.getD p' 0 ∧ n' = r.getD p' 0 ∧
        ts' = (byPair56 p').filter (fun m => decide (0 < maxMult r m)) := by
    intro ps
    induction ps with
    | nil =>
        intro init hinit _ p' n' ts' heq
        exact hinit p' n' ts' heq
    | cons q qs ih =>
        intro init hinit hps p' n' ts' heq
        simp only [List.foldl_cons] at heq
        refine ih _ ?_ (fun x hx => hps x (by simp [hx])) p' n' ts' heq
        intro p0 n0 ts0 hstep
        by_cases hq0 : (r.getD q 0 == 0) = true
        · simp only [hq0, ↓reduceIte] at hstep
          exact hinit p0 n0 ts0 hstep
        · simp only [hq0, Bool.false_eq_true, ↓reduceIte] at hstep
          have hqpos : 0 < r.getD q 0 := by
            have : r.getD q 0 ≠ 0 := fun hz => hq0 (beq_iff_eq.mpr hz)
            omega
          have hq28 : q < 28 := hps q (by simp)
          cases init with
          | none =>
              simp only at hstep
              cases hstep
              exact ⟨hq28, hqpos, rfl, rfl⟩
          | some b =>
              rcases b with ⟨bp, bn, bts⟩
              simp only at hstep
              split_ifs at hstep
              · cases hstep; exact ⟨hq28, hqpos, rfl, rfl⟩
              · exact hinit p0 n0 ts0 hstep
  exact hfold (List.range 28) none (fun _ _ _ hc => by cases hc) (fun q hq => List.mem_range.mp hq) p need ts h

private theorem maxMult_pos_iff (r : List ℕ) (m : ℕ) :
    0 < maxMult r m ↔ ∀ q ∈ maskCols m, 0 < r.getD q 0 := by
  have hfold : ∀ (qs : List ℕ) (init : ℕ),
      0 < qs.foldl (fun acc q => min acc (r.getD q 0)) init ↔ 0 < init ∧ ∀ q ∈ qs, 0 < r.getD q 0 := by
    intro qs
    induction qs with
    | nil => intro init; simp
    | cons a as ih =>
        intro init
        rw [List.foldl_cons, ih]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨hlt, has⟩
          refine ⟨by omega, fun q hq => ?_⟩
          rcases hq with rfl | hqa
          · omega
          · exact has q hqa
        · rintro ⟨hinit, hq⟩
          refine ⟨Nat.lt_min.mpr ⟨hinit, hq a (Or.inl rfl)⟩, fun q hqa => hq q (Or.inr hqa)⟩
  simpa [maxMult] using hfold (maskCols m) 16

private theorem maxMult_le {r : List ℕ} {m q : ℕ} (hq : q ∈ maskCols m) :
    maxMult r m ≤ r.getD q 0 := by
  have hfold : ∀ (qs : List ℕ) (init : ℕ),
      (qs.foldl (fun acc x => min acc (r.getD x 0)) init ≤ init) ∧
      (∀ x ∈ qs, qs.foldl (fun acc y => min acc (r.getD y 0)) init ≤ r.getD x 0) := by
    intro qs
    induction qs with
    | nil => intro init; simp
    | cons a as ih =>
        intro init
        have h := ih (min init (r.getD a 0))
        constructor
        · exact Nat.le_trans h.1 (Nat.min_le_left _ _)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxa
          · exact Nat.le_trans h.1 (Nat.min_le_right _ _)
          · exact h.2 x hxa
  exact (hfold (maskCols m) 16).2 q hq

private theorem le_maxMult_of_le {r : List ℕ} {m c : ℕ} (hc : c ≤ 16)
    (hle : ∀ q ∈ maskCols m, c ≤ r.getD q 0) :
    c ≤ maxMult r m := by
  have hfold : ∀ (qs : List ℕ) (init : ℕ),
      c ≤ init → (∀ q ∈ qs, c ≤ r.getD q 0) →
      c ≤ qs.foldl (fun acc x => min acc (r.getD x 0)) init := by
    intro qs
    induction qs with
    | nil => intro init hi _; exact hi
    | cons a as ih =>
        intro init hi ha
        rw [List.foldl_cons]
        exact ih _ (Nat.le_min.mpr ⟨hi, ha a (by simp)⟩) (fun q hq => ha q (by simp [hq]))
  exact hfold (maskCols m) 16 hc hle

private theorem maskCols_nodup (m : ℕ) : (maskCols m).Nodup :=
  List.nodup_range.filter _

private theorem byPair56_nodup (p : ℕ) : (byPair56 p).Nodup :=
  (List.nodup_range.filter _).filter _

private theorem subMult_spec {r : List ℕ} (_hrlen : r.length = 28) (m c : ℕ) :
    (subMult r m c).length = 28 ∧
    ∀ q < 28, (subMult r m c).getD q 0 =
      if q ∈ maskCols m then r.getD q 0 - c else r.getD q 0 := by
  refine ⟨by simp [subMult], fun q hq => ?_⟩
  simp only [subMult, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hq, Option.map_some, Option.getD_some]
  have hany : (maskCols m).any (· == q) = true ↔ q ∈ maskCols m := by
    simp [List.any_eq_true]
  by_cases hmem : q ∈ maskCols m
  · simp [hany.mpr hmem, hmem]
  · have hfalse : ((maskCols m).any (· == q)) = false := by
      cases h : (maskCols m).any (· == q)
      · rfl
      · exact absurd (hany.mp h) hmem
    simp [hfalse, hmem]

private theorem mem_chooseWithCap_of_split {ts : List ℕ} (hnod : ts.Nodup)
    {ms_p r : List ℕ} (hrlen : r.length = 28) (hms_bound : ms_p.length ≤ 16)
    (hms_mem : ∀ m ∈ ms_p, m ∈ ts)
    (hms_le : ∀ q < 28, (ms_p.countP (hasPair q)) ≤ r.getD q 0) :
    ∃ tt r2, (tt, r2) ∈ chooseWithCap ts r ms_p.length ∧
      tt.Perm ms_p ∧
      r2.length = 28 ∧
      ∀ q < 28, r2.getD q 0 = r.getD q 0 - ms_p.countP (hasPair q) := by
  induction ts generalizing ms_p r with
  | nil =>
      have hnil : ms_p = [] := by
        cases ms_p with
        | nil => rfl
        | cons m _ => exact absurd (hms_mem m (by simp)) (by simp)
      subst hnil
      refine ⟨[], r, ?_, List.Perm.refl _, hrlen, fun q _ => by simp⟩
      simp [chooseWithCap]
  | cons m rest ih =>
      by_cases hlen0 : ms_p.length = 0
      · have hnil : ms_p = [] := List.eq_nil_of_length_eq_zero hlen0
        subst hnil
        refine ⟨[], r, ?_, List.Perm.refl _, hrlen, fun q _ => by simp⟩
        simp [chooseWithCap]
      · have hne0 : (ms_p.length == 0) = false := beq_false_of_ne hlen0
        let c := ms_p.count m
        let ms_rest := ms_p.filter (· != m)
        have hperm_split : ms_p.Perm (List.replicate c m ++ ms_rest) := by
          rw [List.perm_iff_count]
          intro x
          unfold ms_rest; rw [List.count_append, List.count_replicate, filtered_count]
          by_cases hxm : x = m
          · subst hxm; simp [c]
          · simp [hxm, Ne.symm hxm]
        have hc_le_len : c ≤ ms_p.length := List.count_le_length
        have hrest_len : ms_p.length - c = ms_rest.length := by
          have hplen := hperm_split.length_eq
          simp only [List.length_append, List.length_replicate] at hplen
          omega
        have hcount_pair_split : ∀ q < 28,
            ms_p.countP (hasPair q) = (if q ∈ maskCols m then c else 0) + ms_rest.countP (hasPair q) := by
          intro q hq28
          rw [hperm_split.countP_eq, List.countP_append, List.countP_replicate]
          have hq_mem : (q ∈ maskCols m) ↔ hasPair q m = true := by
            simp [maskCols, List.mem_filter, List.mem_range, hq28]
          by_cases hqm : hasPair q m = true
          · simp [hq_mem.mpr hqm, hqm]
          · simp [hqm, hq_mem]
        have hc_le_maxMult : c ≤ maxMult r m := by
          refine le_maxMult_of_le (Nat.le_trans hc_le_len hms_bound) ?_
          intro q hq
          have hq28 : q < 28 := (List.mem_filter.mp hq).1 |> List.mem_range.mp
          have h1 := hcount_pair_split q hq28
          have h2 := hms_le q hq28
          simp only [hq, ↓reduceIte] at h1
          omega
        have hnod' : rest.Nodup := (List.nodup_cons.mp hnod).2
        have hne_mem : m ∉ rest := (List.nodup_cons.mp hnod).1
        let r2 := if c == 0 then r else subMult r m c
        have hr2_len : r2.length = 28 := by
          dsimp only [r2]
          split_ifs
          · exact hrlen
          · exact (subMult_spec hrlen m c).1
        have hr2_get : ∀ q < 28, r2.getD q 0 = r.getD q 0 - (if q ∈ maskCols m then c else 0) := by
          intro q hq28
          dsimp only [r2]
          by_cases hc : (c == 0) = true
          · simp [beq_iff_eq.mp hc]
          · rw [if_neg hc, (subMult_spec hrlen m c).2 q hq28]
            split <;> simp

        have hrest_mem : ∀ x ∈ ms_rest, x ∈ rest := by
          intro x hx
          have hxf := List.mem_filter.mp hx
          have hxts := hms_mem x hxf.1
          rcases List.mem_cons.mp hxts with rfl | hxr
          · simp at hxf
          · exact hxr
        have hrest_le : ∀ q < 28, ms_rest.countP (hasPair q) ≤ r2.getD q 0 := by
          intro q hq28
          rw [hr2_get q hq28]
          have h1 := hcount_pair_split q hq28
          have h2 := hms_le q hq28
          omega
        obtain ⟨tl, r3, htl_mem, htl_perm, hr3_len, hr3_get⟩ :=
          ih hnod' hr2_len (by have := List.length_filter_le (· != m) ms_p; omega) hrest_mem hrest_le
        refine ⟨List.replicate c m ++ tl, r3, ?_, ?_, hr3_len, ?_⟩
        · unfold chooseWithCap
          rw [if_neg (by simp [hlen0])]
          simp only [List.mem_flatMap, List.mem_range, List.mem_map]
          refine ⟨c, Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hc_le_len, hc_le_maxMult⟩), ?_⟩
          refine ⟨(tl, r3), ?_, rfl⟩
          rw [hrest_len]
          exact htl_mem
        · exact ((List.Perm.refl _).append htl_perm).trans hperm_split.symm
        · intro q hq28
          rw [hr3_get q hq28, hr2_get q hq28, hcount_pair_split q hq28]
          omega

private theorem T56_has_pair :
    (T56.all fun m => (List.range 28).any fun q => hasPair q m) = true := by decide

private theorem pickBestPair_isSome {r : List ℕ} (_hrlen : r.length = 28)
    (hpos : ∃ q ∈ List.range 28, r.getD q 0 ≠ 0) :
    (pickBestPair r).isSome = true := by
  have hfold : ∀ (ps : List ℕ) (init : Option (ℕ × ℕ × List ℕ)),
      (init.isSome = true ∨ ∃ q ∈ ps, r.getD q 0 ≠ 0) →
      (ps.foldl (fun best q =>
        let n := r.getD q 0
        if n == 0 then best
        else
          let ts := (byPair56 q).filter fun m => 0 < maxMult r m
          match best with
          | none => some (q, n, ts)
          | some (_, bn, bts) =>
              if ts.length < bts.length || (ts.length == bts.length && bn < n) then some (q, n, ts) else best) init).isSome = true := by
    intro ps
    induction ps with
    | nil =>
        intro init h
        rcases h with hi | ⟨q, hq, _⟩
        · exact hi
        · simp at hq
    | cons a as ih =>
        intro init h
        rw [List.foldl_cons]
        refine ih _ ?_
        by_cases ha : r.getD a 0 = 0
        · have hb : (r.getD a 0 == 0) = true := beq_iff_eq.mpr ha
          simp only [hb, ↓reduceIte]
          rcases h with hi | ⟨q, hq, hne⟩
          · exact Or.inl hi
          · rcases List.mem_cons.mp hq with rfl | hqa
            · exact absurd ha hne
            · exact Or.inr ⟨q, hqa, hne⟩
        · have hb : (r.getD a 0 == 0) = false := beq_false_of_ne ha
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          left
          cases init with
          | none => simp
          | some b => simp; split_ifs <;> simp
  exact hfold (List.range 28) none (Or.inr hpos)

theorem exists_perm_mem_decompDfs :
    ∀ (fuel : ℕ) {ms r : List ℕ},
      ms.length < fuel →
      ms.length ≤ 16 →
      (∀ m ∈ ms, m ∈ T56) →
      r.length = 28 →
      (∀ q < 28, ms.countP (hasPair q) = r.getD q 0) →
      ∃ ms' ∈ decompDfs fuel r, ms'.Perm ms := by
  intro fuel
  induction fuel with
  | zero =>
      intro ms r hfl
      omega
  | succ fuel ih =>
      intro ms r hfl h16 hT hrlen hcnt
      by_cases hall0 : r.all (· == 0) = true
      · have hnil : ms = [] := by
          cases ms with
          | nil => rfl
          | cons m ms' =>
              have hmT : m ∈ T56 := hT m (by simp)
              have hany := List.any_eq_true.mp (List.all_eq_true.mp T56_has_pair m hmT)
              rcases hany with ⟨q, hq, hpm⟩
              have hq28 : q < 28 := List.mem_range.mp hq
              have hcntq := hcnt q hq28
              have hrq0 : r.getD q 0 = 0 := by
                have hmemq : r.getD q 0 ∈ r := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : q < r.length), Option.getD_some]
                  exact List.getElem_mem _
                exact beq_iff_eq.mp (List.all_eq_true.mp hall0 _ hmemq)
              have hcpos : 0 < ((m :: ms').countP (hasPair q)) := by
                rw [List.countP_cons, if_pos hpm]; omega
              omega
        subst hnil
        refine ⟨[], ?_, List.Perm.refl _⟩
        simp [decompDfs, hall0]
      · have hallf : r.all (· == 0) = false := by
          cases h : r.all (· == 0) <;> [rfl; exact absurd h hall0]
        have hpos_q : ∃ q ∈ List.range 28, r.getD q 0 ≠ 0 := by
          have hn : ¬ ∀ x ∈ r, (x == 0) = true := fun hh => hall0 (List.all_eq_true.mpr hh)
          push Not at hn
          obtain ⟨x, hxmem, hxf⟩ := hn
          obtain ⟨q, hqlt, hqx⟩ := List.mem_iff_getElem.mp hxmem
          refine ⟨q, List.mem_range.mpr (by omega), ?_⟩
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqlt, Option.getD_some, hqx]
          intro heq
          simp [heq] at hxf
        obtain ⟨⟨p, need, ts⟩, hpick⟩ := Option.isSome_iff_exists.mp (pickBestPair_isSome hrlen hpos_q)
        obtain ⟨hp28, hppos, rfl, rfl⟩ := pickBestPair_spec hpick
        let ms_p := ms.filter (hasPair p)
        let ms_rest := ms.filter (fun m => !(hasPair p m))
        have hperm_ms : ms.Perm (ms_p ++ ms_rest) := by
          rw [List.perm_iff_count]
          intro x
          unfold ms_p ms_rest; rw [List.count_append, filtered_count, filtered_count]
          cases hp : hasPair p x <;> simp
        have hmsp_len : ms_p.length = r.getD p 0 := by
          rw [← hcnt p hp28, List.countP_eq_length_filter]
        have hcount_split : ∀ q < 28,
            r.getD q 0 = ms_p.countP (hasPair q) + ms_rest.countP (hasPair q) := by
          intro q hq28
          rw [← hcnt q hq28, hperm_ms.countP_eq, List.countP_append]
        have hmsp_mem : ∀ m ∈ ms_p, m ∈ (byPair56 p).filter (fun m => decide (0 < maxMult r m)) := by
          intro m hm
          have hmf := List.mem_filter.mp hm
          rw [List.mem_filter, decide_eq_true_eq]
          refine ⟨List.mem_filter.mpr ⟨hT m hmf.1, hmf.2⟩, (maxMult_pos_iff r m).mpr ?_⟩
          intro q hq
          have hq28 : q < 28 := List.mem_range.mp (List.mem_filter.mp hq).1
          have hqm : hasPair q m = true := (List.mem_filter.mp hq).2
          have hpos_msp : 0 < ms_p.countP (hasPair q) :=
            List.countP_pos_iff.mpr ⟨m, hm, hqm⟩
          have hsplit := hcount_split q hq28
          omega
        have hmsp_le : ∀ q < 28, ms_p.countP (hasPair q) ≤ r.getD q 0 := by
          intro q hq28; have := hcount_split q hq28; omega
        have hmsp_16 : ms_p.length ≤ 16 := Nat.le_trans (List.length_filter_le _ _) h16
        have hnod_ts : ((byPair56 p).filter (fun m => decide (0 < maxMult r m))).Nodup :=
          (byPair56_nodup p).filter _
        obtain ⟨tt, r2, htt_mem, htt_perm, hr2_len, hr2_get⟩ :=
          mem_chooseWithCap_of_split hnod_ts hrlen hmsp_16 hmsp_mem hmsp_le
        have hrest_cnt : ∀ q < 28, ms_rest.countP (hasPair q) = r2.getD q 0 := by
          intro q hq28; rw [hr2_get q hq28]; have := hcount_split q hq28; omega
        have hrest_len_lt : ms_rest.length < ms.length := by
          have := hperm_ms.length_eq
          rw [List.length_append] at this
          omega
        have hrest_fuel : ms_rest.length < fuel := by omega
        have hrest_16 : ms_rest.length ≤ 16 := by omega
        have hrest_T : ∀ m ∈ ms_rest, m ∈ T56 := fun m hm => hT m (List.mem_filter.mp hm).1
        obtain ⟨tl, htl_mem, htl_perm⟩ := ih hrest_fuel hrest_16 hrest_T hr2_len hrest_cnt
        refine ⟨tt ++ tl, ?_, ?_⟩
        · unfold decompDfs
          simp only [hallf, Bool.false_eq_true, ↓reduceIte, hpick]
          simp only [List.mem_flatMap, List.mem_map]
          refine ⟨(tt, r2), ?_, tl, htl_mem, rfl⟩
          rw [← hmsp_len]; exact htt_mem
        · exact (htt_perm.append htl_perm).trans hperm_ms.symm

theorem stageB_of_decompDfs {t : BTree (List ℕ × Cert112)} {d : List ℕ}
    (hchk : (decompDfs 17 (rOf d)).all (fun ms' => t.containsFst (canonMask16 ms')) = true) :
    ∀ ms : List ℕ, validDecomp112 d ms = true → canonMask16 ms ∈ t.toList.map Prod.fst := by
  intro ms hvalid
  unfold validDecomp112 at hvalid
  simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
  obtain ⟨⟨⟨hms_len, _⟩, hms_mask⟩, hms_pair⟩ := hvalid
  have hT : ∀ m ∈ ms, m ∈ T56 := by
    intro m hm
    have h := List.all_eq_true.mp hms_mask m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact List.mem_filter.mpr ⟨List.mem_range.mpr h.1, beq_iff_eq.mpr h.2⟩
  have hrlen : (rOf d).length = 28 := by simp [rOf]
  have hcnt : ∀ q < 28, ms.countP (hasPair q) = (rOf d).getD q 0 := by
    intro q hq28
    have hpk := beq_iff_eq.mp (List.all_eq_true.mp hms_pair ⟨q, hq28⟩ (List.mem_finRange _))
    simp only [rOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp; omega : q < (List.finRange 28).length),
      List.getElem_finRange, Option.map_some, Option.getD_some]
    have hcp : ms.countP (hasPair q) =
        ms.countP (fun m => m.testBit (pairs8.getD q (0, 0)).1 && m.testBit (pairs8.getD q (0, 0)).2) := by
      rfl
    change ms.countP (hasPair q) + d.getD q 0 = cap8.getD q 0 at hpk
    exact (Nat.eq_sub_of_add_eq hpk)

  obtain ⟨ms', hms'_mem, hms'_perm⟩ :=
    exists_perm_mem_decompDfs 17 (by omega) (by omega) hT hrlen hcnt
  rw [← canonMask16_perm hms'_perm]
  exact BTree.containsFst_sound (List.all_eq_true.mp hchk ms' hms'_mem)

#print axioms stageB_of_decompDfs
end LeapsInBounds.Proofs.OneLow112
