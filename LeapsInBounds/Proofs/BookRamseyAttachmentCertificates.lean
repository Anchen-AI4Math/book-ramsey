module

public import LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
public import LeapsInBounds.Proofs.BookRamseyPaperCounts

@[expose] public section

/-!
# Section 3.1 / 3.6: the attachment certificates of a rooted neighbourhood

Sections 3.1 and 3.6 of the preprint exclude the rooted path/cycle profiles of a
maximum-degree vertex by attaching the vertices of `T` one at a time.  This
module formalises the *graph-theoretic derivation* of that argument; the only
input left open is the per-profile integer weighting, which is an explicit
hypothesis (`HasSeparatingWeights`) and can be supplied from
`certificates/degree12-profiles.json` and
`theory/profile-certificates/degree{9,10,11}-profiles.json`.

Let `v` be the root, `S` its red neighbourhood, `T` its blue neighbourhood and
`H` the red graph induced on `S`.  A vertex `z ∈ T` is described by its
*attachment mask* `mask A S z`, the set of its red neighbours in `S`.  The
certificate scores a mask by a nonnegative integer combination of two kinds of
terms:

* `termCap A S u u = |S| − 1 − dH u` for a vertex `u ∈ S`, charged when
  `u ∈ mask`; this is the red degree still available to `u` outside `S ∪ {v}`.
* `termCap A S u w` for a pair `u ≠ w` of `S`, charged when the pair is
  monochromatic with the attachment: `1 − cH u w` on a red pair charged when both
  ends are in the mask, `9 − (|S| − 2 − dH u − dH w + cH u w)` on a blue pair
  charged when both ends are outside it.

The three rows of the derivation are:

1. `sum_termSat_le_termCap` — every term's total over `T` is at most its
   capacity.  The vertex row is the degree ceiling, the red row is
   `red_cap_T_general`, the blue row is `blue_cap_T_general`.
2. `sum_charge_le_budget` — summing the first row with the nonnegative weights
   gives `∑ z ∈ T, charge (mask z) ≤ budget`.
3. `allowed_mask` — the mask of an actual vertex of `T` satisfies the three
   admissibility conditions that the checkers impose: the blue page cap on the
   spine `(v, z)` bounds `|mask|`, the blue page cap on the spine `(u, z)` bounds
   the blue neighbourhood of `u` inside `S \ mask`, and no zero-capacity term is
   charged (a consequence of the first row).

`exclude_of_weighted_certificate` then feeds the second and third rows into
`BookRamseyPaperCounts.excludes_attachment_profile`.  `allowed` is the same
predicate for every root degree: at `|S| = 12` it reads `|mask| ≤ 10`, at
`|S| = 11` it reads `|mask| ≤ 8`, at `|S| = 10` `|mask| ≤ 6` and at `|S| = 9`
`|mask| ≤ 4`, which are exactly the bounds that `verification/check_profiles.py`
and `theory/replay_profiles.py` enforce.

`no_root_of_degree_of_coverage` is the interface that remains: it takes the
per-profile weighting as a hypothesis and concludes that no vertex has red degree
`d`.
-/

namespace LeapsInBounds.Proofs.BookRamseyAttachmentCertificates

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDegreeTwelve
open LeapsInBounds.Proofs.BookRamseyNeighborhoodProfiles
open LeapsInBounds.Proofs.BookRamseyPaperCounts

/-! ### Attachment masks -/

/-- The attachment mask of `z`: its red neighbours inside `S`. -/
def mask (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (z : Fin 25) : Finset (Fin 25) :=
  S.filter (fun u => A z u = 1)

theorem mask_subset (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (z : Fin 25) :
    mask A S z ⊆ S := Finset.filter_subset _ _

@[simp] theorem mem_mask {A : Fin 25 → Fin 25 → ℤ} {S : Finset (Fin 25)} {z u : Fin 25} :
    u ∈ mask A S z ↔ u ∈ S ∧ A z u = 1 := by simp [mask]

/-! ### Terms, capacities and charges -/

/-- Capacity of the term at the ordered pair `(u, w)` of `S`. -/
def termCap (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (u w : Fin 25) : ℤ :=
  if u = w then (S.card : ℤ) - 1 - dH A S u
  else if A u w = 1 then 1 - cH A S u w
  else 9 - ((S.card : ℤ) - 2 - dH A S u - dH A S w + cH A S u w)

/-- Whether the term at `(u, w)` is charged by the attachment `m`. -/
def termSat (A : Fin 25 → Fin 25 → ℤ) (m : Finset (Fin 25)) (u w : Fin 25) : ℤ :=
  if u = w then (if u ∈ m then 1 else 0)
  else if A u w = 1 then (if u ∈ m ∧ w ∈ m then 1 else 0)
  else (if u ∉ m ∧ w ∉ m then 1 else 0)

/-- Charge of an attachment mask under the weighting `wt`. -/
def charge (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (wt : Fin 25 → Fin 25 → ℕ)
    (m : Finset (Fin 25)) : ℤ :=
  ∑ u ∈ S, ∑ w ∈ S, (wt u w : ℤ) * termSat A m u w

/-- Total capacity of the weighting `wt`. -/
def budget (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (wt : Fin 25 → Fin 25 → ℕ) : ℤ :=
  ∑ u ∈ S, ∑ w ∈ S, (wt u w : ℤ) * termCap A S u w

theorem termSat_nonneg {A : Fin 25 → Fin 25 → ℤ} (m : Finset (Fin 25)) (u w : Fin 25) :
    0 ≤ termSat A m u w := by
  unfold termSat
  by_cases h1 : u = w
  · rw [if_pos h1]
    split_ifs <;> omega
  · rw [if_neg h1]
    by_cases h2 : A u w = 1
    · rw [if_pos h2]
      split_ifs <;> omega
    · rw [if_neg h2]
      split_ifs <;> omega

/-! ### Row one: every term is bounded by its capacity -/

/-- **Row one.**  The total charge of the term at `(u, w)` over the vertices of `T`
is at most the capacity of that term. -/
theorem sum_termSat_le_termCap {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v u w : Fin 25} (hu : u ∈ S) (hw : w ∈ S)
    (hS : ∀ x ∈ S, A v x = 1) (hvS : v ∉ S) (hvT : v ∉ T) (hdisj : Disjoint S T)
    (hcover : insert v (S ∪ T) = Finset.univ) (hdeg : deg A u ≤ (S.card : ℤ)) :
    (∑ z ∈ T, termSat A (mask A S z) u w) ≤ termCap A S u w := by
  by_cases hne : u = w
  · subst w
    have hterm (z : Fin 25) : termSat A (mask A S z) u u = A z u := by
      unfold termSat
      rw [if_pos rfl]
      have hmem : u ∈ mask A S z ↔ A z u = 1 := by
        simp only [mask, Finset.mem_filter, hu, true_and]
      by_cases hz : A z u = 1
      · rw [if_pos (hmem.mpr hz), hz]
      · rw [if_neg (fun hm => hz (hmem.mp hm))]
        rcases h.binary z u with hb | hb
        · exact hb.symm
        · exact absurd hb hz
    simp only [hterm]
    have hpart := deg_partition h hvS hvT hdisj hcover (u := u)
    have hvu : A u v = 1 := by rw [h.symm u v, hS u hu]
    unfold termCap
    rw [if_pos rfl]
    omega
  · rcases h.binary u w with hb | hr
    · have hterm (z : Fin 25) : termSat A (mask A S z) u w = (1 - A z u) * (1 - A z w) := by
        unfold termSat
        rw [if_neg hne, if_neg (by omega)]
        have hmu : u ∉ mask A S z ↔ A z u = 0 := by
          simp only [mask, Finset.mem_filter, hu, true_and]
          rcases h.binary z u with h0 | h0 <;> simp [h0]
        have hmw : w ∉ mask A S z ↔ A z w = 0 := by
          simp only [mask, Finset.mem_filter, hw, true_and]
          rcases h.binary z w with h0 | h0 <;> simp [h0]
        simp only [hmu, hmw]
        rcases h.binary z u with h0 | h0 <;> rcases h.binary z w with h0' | h0' <;>
          simp [h0, h0']
      simp only [hterm]
      have hcap := blue_cap_T_general h hu hw hne hb hS hvS hvT hdisj hcover
      unfold termCap
      rw [if_neg hne, if_neg (by omega)]
      linarith
    · have hterm (z : Fin 25) : termSat A (mask A S z) u w = A z u * A z w := by
        unfold termSat
        rw [if_neg hne, if_pos hr]
        have hmu : u ∈ mask A S z ↔ A z u = 1 := by
          simp only [mask, Finset.mem_filter, hu, true_and]
        have hmw : w ∈ mask A S z ↔ A z w = 1 := by
          simp only [mask, Finset.mem_filter, hw, true_and]
        simp only [hmu, hmw]
        rcases h.binary z u with h0 | h0 <;> rcases h.binary z w with h0' | h0' <;>
          simp [h0, h0']
      simp only [hterm]
      have hcap := red_cap_T_general h hu hw hS hvS hvT hdisj hcover hr
      unfold termCap
      rw [if_neg hne, if_pos hr]
      exact hcap

/-! ### Row two: the weighted sum over `T` is at most the budget -/

/-- **Row two.**  Summing row one with the nonnegative weights `wt` gives
`∑ z ∈ T, charge (mask z) ≤ budget`. -/
theorem sum_charge_le_budget {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v : Fin 25}
    (hS : ∀ x ∈ S, A v x = 1) (hvS : v ∉ S) (hvT : v ∉ T) (hdisj : Disjoint S T)
    (hcover : insert v (S ∪ T) = Finset.univ) (hdeg : ∀ u, deg A u ≤ (S.card : ℤ))
    (wt : Fin 25 → Fin 25 → ℕ) :
    (∑ z ∈ T, charge A S wt (mask A S z)) ≤ budget A S wt := by
  unfold charge budget
  have hswap : (∑ z ∈ T, ∑ u ∈ S, ∑ w ∈ S, (wt u w : ℤ) * termSat A (mask A S z) u w) =
      ∑ u ∈ S, ∑ w ∈ S, ∑ z ∈ T, (wt u w : ℤ) * termSat A (mask A S z) u w := by
    calc (∑ z ∈ T, ∑ u ∈ S, ∑ w ∈ S, (wt u w : ℤ) * termSat A (mask A S z) u w)
        = ∑ z ∈ T, ∑ w ∈ S, ∑ u ∈ S, (wt u w : ℤ) * termSat A (mask A S z) u w :=
          Finset.sum_congr rfl (fun z _ => Finset.sum_comm)
      _ = ∑ w ∈ S, ∑ z ∈ T, ∑ u ∈ S, (wt u w : ℤ) * termSat A (mask A S z) u w := Finset.sum_comm
      _ = ∑ w ∈ S, ∑ u ∈ S, ∑ z ∈ T, (wt u w : ℤ) * termSat A (mask A S z) u w :=
          Finset.sum_congr rfl (fun w _ => Finset.sum_comm)
      _ = ∑ u ∈ S, ∑ w ∈ S, ∑ z ∈ T, (wt u w : ℤ) * termSat A (mask A S z) u w := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun w hw => ?_))
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_termSat_le_termCap h hu hw hS hvS hvT hdisj hcover (hdeg u)) (Nat.cast_nonneg _)

/-! ### Row three: the mask of an actual vertex of `T` is admissible -/

/-- The admissibility conditions that both checkers impose on an attachment mask.
The first bound is `|m| + max 0 (14 − |S|) ≤ |S|`, which reads `|m| ≤ 10` at
`|S| = 12`, `|m| ≤ 8` at `|S| = 11`, `|m| ≤ 6` at `|S| = 10` and `|m| ≤ 4` at
`|S| = 9`. -/
def allowed (A : Fin 25 → Fin 25 → ℤ) (S : Finset (Fin 25)) (m : Finset (Fin 25)) : Prop :=
  m ⊆ S ∧
  (m.card : ℤ) + max 0 (14 - (S.card : ℤ)) ≤ (S.card : ℤ) ∧
  (∀ u ∈ S \ m, (((S \ m).erase u).filter (fun w => A u w = 0)).card ≤ 9) ∧
  (∀ u ∈ S, ∀ w ∈ S, u ≠ w → termCap A S u w ≤ 0 → termSat A m u w ≤ 0)

theorem card_filter_eq_sum (S : Finset (Fin 25)) (p : Fin 25 → Prop) [DecidablePred p] :
    ((S.filter p).card : ℤ) = ∑ x ∈ S, if p x then 1 else 0 := by
  have h : ((S.filter p).card : ℤ) = ∑ x ∈ S.filter p, (1 : ℤ) :=
    by exact_mod_cast Finset.card_eq_sum_ones (S.filter p)
  rw [h, Finset.sum_filter]

/-- **Row three.**  The attachment mask of a vertex `z ∈ T` is admissible. -/
theorem allowed_mask {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v z : Fin 25}
    (hS : ∀ x ∈ S, A v x = 1) (hT : ∀ z ∈ T, A v z = 0)
    (hvS : v ∉ S) (hvT : v ∉ T) (hdisj : Disjoint S T)
    (hcover : insert v (S ∪ T) = Finset.univ)
    (hdeg : ∀ u, deg A u ≤ (S.card : ℤ)) (hz : z ∈ T) :
    allowed A S (mask A S z) := by
  refine ⟨mask_subset A S z, ?_, ?_, ?_⟩
  · -- the blue page cap on the spine `(v, z)` bounds `|mask|`
    have hcard : ((mask A S z).card : ℤ) = dH A S z := by
      unfold mask
      rw [card_filter_eq_sum]
      unfold dH
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rcases h.binary z u with h0 | h0 <;> simp [h0]
    have hpart := deg_partition h hvS hvT hdisj hcover (u := z)
    have hzv : A z v = 0 := by rw [h.symm z v, hT z hz]
    have hvz : v ≠ z := by
      intro he
      exact hvT (by rw [he]; exact hz)
    have hcap := h.blue_cap v z hvz (hT z hz)
    unfold common at hcap
    have hsub : (∑ x ∈ T.erase z, blueAdj A v x * blueAdj A x z) ≤
        ∑ x, blueAdj A v x * blueAdj A x z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => mul_nonneg (blueAdj_nonneg h v x) (blueAdj_nonneg h x z))
    have hTterm : (∑ x ∈ T.erase z, blueAdj A v x * blueAdj A x z) =
        (T.card : ℤ) - 1 - ∑ x ∈ T, A z x := by
      have hpw (x : Fin 25) (hx : x ∈ T.erase z) : blueAdj A v x * blueAdj A x z = 1 - A z x := by
        have hxT : x ∈ T := Finset.mem_of_mem_erase hx
        have hxz : x ≠ z := Finset.ne_of_mem_erase hx
        have hvx : v ≠ x := by
          intro he
          exact hvT (by rw [he]; exact hxT)
        unfold blueAdj
        rw [if_neg hvx, if_neg hxz, hT x hxT, h.symm x z]
        ring
      rw [Finset.sum_congr rfl (fun x hx => hpw x hx)]
      have hfull : (∑ x ∈ T, (1 - A z x)) = (T.card : ℤ) - ∑ x ∈ T, A z x := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have herase : (∑ x ∈ T.erase z, (1 - A z x)) = (∑ x ∈ T, (1 - A z x)) - 1 := by
        rw [← Finset.add_sum_erase T (fun x => 1 - A z x) hz, h.loopless z]
        ring
      rw [herase, hfull]
      ring
    rw [hTterm] at hsub
    have hTcard := card_T hvS hvT hdisj hcover
    have hj : max 0 (14 - (S.card : ℤ)) ≤ ∑ x ∈ T, A z x := by
      refine max_le (Finset.sum_nonneg (fun x _ => entry_nonneg h z x)) ?_
      rw [hTcard] at hsub
      linarith
    have hdegz := hdeg z
    rw [hpart, hzv, zero_add] at hdegz
    have hsymm : (∑ z_1 ∈ T, A z_1 z) = ∑ x ∈ T, A z x :=
      Finset.sum_congr rfl (fun x _ => h.symm x z)
    rw [hsymm] at hdegz
    rw [hcard]
    linarith
  · -- the blue page cap on the spine `(u, z)` bounds the blue neighbourhood of
    -- `u` inside `S \ mask`
    intro u hu
    obtain ⟨huS, hum⟩ := Finset.mem_sdiff.mp hu
    have hzu : A u z = 0 := by
      rw [h.symm u z]
      rcases h.binary z u with h0 | h1
      · exact h0
      · exact absurd (mem_mask.mpr ⟨huS, h1⟩) hum
    have huz : u ≠ z := by
      intro he
      exact Finset.disjoint_left.mp hdisj huS (by rw [he]; exact hz)
    have hcap := h.blue_cap u z huz hzu
    unfold common at hcap
    let B : Finset (Fin 25) := S \ mask A S z
    have hsub : (∑ x ∈ B.erase u, blueAdj A u x * blueAdj A x z) ≤
        ∑ x, blueAdj A u x * blueAdj A x z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => mul_nonneg (blueAdj_nonneg h u x) (blueAdj_nonneg h x z))
    have hterm : (∑ x ∈ B.erase u, blueAdj A u x * blueAdj A x z) =
        (((B.erase u).filter (fun w => A u w = 0)).card : ℤ) := by
      have hpw (x : Fin 25) (hx : x ∈ B.erase u) : blueAdj A u x * blueAdj A x z =
          if A u x = 0 then (1 : ℤ) else 0 := by
        have hxu : x ≠ u := Finset.ne_of_mem_erase hx
        obtain ⟨hxS, hxm⟩ := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)
        have hxz : x ≠ z := by
          intro he
          exact Finset.disjoint_left.mp hdisj hxS (by rw [he]; exact hz)
        have hzx : A z x = 0 := by
          rcases h.binary z x with h0 | h1
          · exact h0
          · exact absurd (mem_mask.mpr ⟨hxS, h1⟩) hxm
        unfold blueAdj
        rw [if_neg (Ne.symm hxu), if_neg hxz, h.symm x z, hzx]
        rcases h.binary u x with h0 | h0 <;> simp [h0]
      rw [Finset.sum_congr rfl (fun x hx => hpw x hx)]
      exact (card_filter_eq_sum (B.erase u) (fun w => A u w = 0)).symm
    rw [hterm] at hsub
    have hle : (((B.erase u).filter (fun w => A u w = 0)).card : ℤ) ≤ 9 := by linarith
    exact_mod_cast hle
  · -- no zero-capacity term is charged: row one forces every charge to vanish
    intro u hu w hw hne hcap0
    have hrow := sum_termSat_le_termCap h hu hw hS hvS hvT hdisj hcover (hdeg u)
    have hnn : ∀ z' ∈ T, 0 ≤ termSat A (mask A S z') u w :=
      fun z' _ => termSat_nonneg _ u w
    have hsum0 : (∑ z' ∈ T, termSat A (mask A S z') u w) = 0 := by
      have hle : (∑ z' ∈ T, termSat A (mask A S z') u w) ≤ 0 := by linarith
      exact le_antisymm hle (Finset.sum_nonneg hnn)
    have hz0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 z hz
    linarith

/-! ### The exclusion theorem and the per-profile interface -/

/-- A weighting of the terms of the red neighbourhood whose budget is strictly
separated by the charge of every admissible attachment.  This is the per-profile
obligation that the JSON certificates supply. -/
def HasSeparatingWeights (A : Fin 25 → Fin 25 → ℤ) (S T : Finset (Fin 25)) : Prop :=
  ∃ wt : Fin 25 → Fin 25 → ℕ,
    ∀ m, allowed A S m → budget A S wt < (T.card : ℤ) * charge A S wt m

/-- **The weighted exclusion.**  Rows one to three plus a separating weighting
rule out the rooted neighbourhood. -/
theorem exclude_of_weighted_certificate {A : Fin 25 → Fin 25 → ℤ} (h : Avoiding 2 9 A)
    {S T : Finset (Fin 25)} {v : Fin 25} (r : RootedSetup A v S T) (hTne : T.Nonempty)
    (wt : Fin 25 → Fin 25 → ℕ)
    (cert : ∀ m, allowed A S m → budget A S wt < (T.card : ℤ) * charge A S wt m) :
    False :=
  excludes_attachment_profile T hTne (allowed A S) (charge A S wt) (budget A S wt) cert
    ⟨mask A S,
      fun _ hz => allowed_mask h r.red_in_S r.blue_in_T r.v_not_in_S r.v_not_in_T
        r.disjoint r.cover r.degree_ceiling hz,
      sum_charge_le_budget h r.red_in_S r.v_not_in_S r.v_not_in_T r.disjoint r.cover
        r.degree_ceiling wt⟩

/-- **The coverage interface.**  If every rooted neighbourhood of size `d` that
survives the two hand reasons carries a separating weighting, then no vertex has
red degree `d`.  The hypothesis `cov` is exactly the union of the per-profile
certificates. -/
theorem no_root_of_degree_of_coverage {d : ℕ} (hd : d ≤ 23)
    (cov : ∀ (A : Fin 25 → Fin 25 → ℤ) (v : Fin 25) (S T : Finset (Fin 25)),
      Avoiding 2 9 A → RootedSetup A v S T → S.card = d →
      ¬ InternalExcluded A S → ¬ HandExcluded A S → HasSeparatingWeights A S T) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → (∀ u, deg A u ≤ (d : ℤ)) → ∀ i, deg A i ≠ d := by
  intro A h hdeg i hdegi
  let S : Finset (Fin 25) := redNeighbors A i
  let T : Finset (Fin 25) := Finset.univ \ insert i S
  have hScard : S.card = d := by
    have hc := card_redNeighbors h i
    have h1 : ((redNeighbors A i).card : ℤ) = (d : ℤ) := by omega
    exact_mod_cast h1
  have hiS : i ∉ S := by
    intro hm
    have h0 := mem_redNeighbors.mp hm
    rw [h.loopless i] at h0
    omega
  have r : RootedSetup A i S T := by
    refine ⟨?_, ?_, hiS, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact mem_redNeighbors.mp hx
    · intro z hz
      simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and] at hz
      have hzS : z ∉ S := fun hm => hz (Or.inr hm)
      rcases h.binary i z with h0 | h1
      · exact h0
      · exact absurd (mem_redNeighbors.mpr h1) hzS
    · simp [T]
    · rw [Finset.disjoint_left]
      intro x hxS hxT
      simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, true_and] at hxT
      exact hxT (Or.inr hxS)
    · ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hx : x = i
      · exact Or.inl hx
      · by_cases hxS : x ∈ S
        · exact Or.inr (Or.inl hxS)
        · refine Or.inr (Or.inr ?_)
          simp [T, hx, hxS]
    · intro u
      have h2 : (S.card : ℤ) = (d : ℤ) := by exact_mod_cast hScard
      rw [h2]
      exact hdeg u
  have hnint : ¬ InternalExcluded A S := not_internalExcluded h r.red_in_S
  have hnhand : ¬ HandExcluded A S :=
    not_handExcluded h r.red_in_S r.v_not_in_S r.v_not_in_T r.disjoint r.cover
  obtain ⟨wt, hwt⟩ := cov A i S T h r hScard hnint hnhand
  have hTne : T.Nonempty := by
    have h1 := card_T r.v_not_in_S r.v_not_in_T r.disjoint r.cover
    have h2 : (S.card : ℤ) = (d : ℤ) := by exact_mod_cast hScard
    rw [h2] at h1
    exact Finset.card_pos.mp (by omega)
  exact exclude_of_weighted_certificate h r hTne wt hwt

/-! ### The two degree stages of Section 3.1 from the coverage hypotheses -/

/-- Root degree twelve: the coverage hypothesis plus the proven ceiling
`BookRamseyDegreeTwelve.maximum_degree_le_twelve` excludes every vertex of red
degree twelve. -/
theorem exclude_degree_twelve_of_coverage
    (cov : ∀ (A : Fin 25 → Fin 25 → ℤ) (v : Fin 25) (S T : Finset (Fin 25)),
      Avoiding 2 9 A → RootedSetup A v S T → S.card = 12 →
      ¬ InternalExcluded A S → ¬ HandExcluded A S → HasSeparatingWeights A S T) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≠ 12 := by
  intro A h
  have h12 : ∀ u, deg A u ≤ (12 : ℤ) := fun u => by
    have := maximum_degree_le_twelve A h u
    omega
  exact no_root_of_degree_of_coverage (by decide) cov A h h12

/-- Root degree eleven: the coverage hypothesis excludes every vertex of red
degree eleven, given the ceiling `Δ ≤ 11` that the degree-twelve stage supplies. -/
theorem exclude_degree_eleven_of_coverage
    (cov : ∀ (A : Fin 25 → Fin 25 → ℤ) (v : Fin 25) (S T : Finset (Fin 25)),
      Avoiding 2 9 A → RootedSetup A v S T → S.card = 11 →
      ¬ InternalExcluded A S → ¬ HandExcluded A S → HasSeparatingWeights A S T) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → (∀ u, deg A u ≤ 11) → ∀ i, deg A i ≠ 11 := by
  intro A h h11
  have h11' : ∀ u, deg A u ≤ (11 : ℤ) := fun u => by
    have := h11 u
    omega
  exact no_root_of_degree_of_coverage (by decide) cov A h h11'

/-- **Section 3.1.**  The two coverage hypotheses give the degree ceiling
`Δ ≤ 10`.  What is left of Section 3.1 is exactly the two hypotheses: for each
rooted neighbourhood of size twelve or eleven that survives the `internal` and
`hand` reasons, a separating weighting of its terms. -/
theorem maximum_degree_le_ten_of_coverage
    (cov12 : ∀ (A : Fin 25 → Fin 25 → ℤ) (v : Fin 25) (S T : Finset (Fin 25)),
      Avoiding 2 9 A → RootedSetup A v S T → S.card = 12 →
      ¬ InternalExcluded A S → ¬ HandExcluded A S → HasSeparatingWeights A S T)
    (cov11 : ∀ (A : Fin 25 → Fin 25 → ℤ) (v : Fin 25) (S T : Finset (Fin 25)),
      Avoiding 2 9 A → RootedSetup A v S T → S.card = 11 →
      ¬ InternalExcluded A S → ¬ HandExcluded A S → HasSeparatingWeights A S T) :
    ∀ A : Fin 25 → Fin 25 → ℤ, Avoiding 2 9 A → ∀ i, deg A i ≤ 10 := by
  intro A h i
  have hmax := maximum_degree_le_twelve A h
  have h12 := exclude_degree_twelve_of_coverage cov12 A h
  have h11 := exclude_degree_eleven_of_coverage cov11 A h (fun u => by
    have := hmax u
    have := h12 u
    omega)
  have := hmax i
  have := h12 i
  have := h11 i
  omega

end LeapsInBounds.Proofs.BookRamseyAttachmentCertificates
