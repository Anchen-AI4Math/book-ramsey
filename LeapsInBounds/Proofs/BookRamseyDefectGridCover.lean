module
public import LeapsInBounds.Proofs.BookRamseyDefectGridScan
public import LeapsInBounds.Proofs.BookRamseyDefectDuoTransport
public import LeapsInBounds.Proofs.WeightedEdgeCover
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Dual
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096


open WeightedEdgeCover


namespace Grid
open Duo

abbrev Counts := List ℕ
variable {r : Layout}
def low (r : Layout) (a b : Counts) (e : ℤ) (j : J r.d) :=
  max 0 (shortened (rootCells r.d.model) j a (partner r).val e +
    shortened (rootCells r.d.model) j b (pivot r).val e -
    room 20 (rootCells r.d.model) j (pivot r).val (partner r).val)

def high (r : Layout) (a b : Counts) (e : ℤ) (j : J r.d) :=
  min (shortened (rootCells r.d.model) j a (partner r).val e)
    (shortened (rootCells r.d.model) j b (pivot r).val e)

def same (r : Layout) (a b : Counts) (j : J r.d) (n : ℤ) (k : Key) :=
  decide (bits r.d k.1 j = a.getD j.val 0 ∧ bits r.d k.2 j = b.getD j.val 0 ∧
    bits r.d (k.1 &&& k.2) j = n)

structure Pins (r : Layout) where
  x : ℕ
  y : ℕ
  hx : x < (rootCells r.d.model).length
  hy : y < (rootCells r.d.model).length
  ne : pivot r ≠ partner r
  sx : bitmaskToFinset 20 ((rootCells r.d.model).getD x 0) = {pivot r}
  sy : bitmaskToFinset 20 ((rootCells r.d.model).getD y 0) = {partner r}
  ux : ∀ w : V, r.d.M.getD w.val 0 = r.d.M.getD (pivot r).val 0 → w = pivot r
  uy : ∀ w : V, r.d.M.getD w.val 0 = r.d.M.getD (partner r).val 0 → w = partner r

def test (p : Pins r) (a b : Counts) (ks : List Key) :=
  let e : ℤ := a.getD p.y 0
  decide (e ≠ (b.getD p.x 0 : ℤ)) ||
  scan (low r a b e) (high r a b e) (same r a b)
    (List.finRange (rootCells r.d.model).length) (r.d.model.pairCap (pivot r) (partner r) e) ks

def fan (p : Pins r) (a : Counts) : List Counts → List (List Key) → Bool
  | [],_ => true
  | _::_,[] => false
  | b::bs,k::ks => test p a b k && fan p a bs ks

theorem fan_spec {p : Pins r} {a b : Counts} {bs : List Counts} {ks : List (List Key)}
    (hf : fan p a bs ks = true) (hb : b ∈ bs) :
    ∃ k ∈ ks, test p a b k = true := by
  induction bs generalizing ks with
  | nil => simp at hb
  | cons c cs ih =>
    cases ks with
    | nil => simp [fan] at hf
    | cons k ks =>
      simp only [fan,Bool.and_eq_true] at hf
      rcases List.mem_cons.mp hb with h|h
      · subst c
        exact ⟨k,by simp,hf.1⟩
      · obtain ⟨d,hd,ok⟩ := ih hf.2 h
        exact ⟨d,List.mem_cons_of_mem _ hd,ok⟩

def Covered (p : Pins r) (a : Counts) (bs : List Counts) : Prop :=
  ∃ ks, fan p a bs ks = true ∧ solved r ks.flatten

theorem accept {p : Pins r} {a : Counts} {bs : List Counts} (ks : List (List Key))
    {ts : List Key} (s : solved r ts)
    (h : ks.flatten.all (fun x => decide (x ∈ ts)) = true)
    (f : fan p a bs ks = true) : Covered p a bs :=
  ⟨ks,f,fun z hz => s z (of_decide_eq_true (List.all_eq_true.mp h z hz))⟩

theorem closed (p : Pins r) (as bs : List Counts)
    (cov : ∀ a ∈ as, Covered p a bs)
    {A : Fin 25 → Fin 25 → ℤ}
    {α : Fin 5 ≃ {u // u ∈ lowVertices A}}
    {β : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A}}
    (h : RealizedQuot r.d.model A α β)
    (ha : highCounts (qm := r.d.model) β (rootCells r.d.model) (pivot r) ∈ as)
    (hb : highCounts (qm := r.d.model) β (rootCells r.d.model) (partner r) ∈ bs) : False := by
  obtain ⟨ks,f,s⟩ := cov _ ha
  obtain ⟨k,hk,t⟩ := fan_spec f hb
  let e := A (β (pivot r)).1 (β (partner r)).1
  have ea : actual r.d β (pivot r) ⟨p.y,p.hy⟩ = e := by
    unfold actual
    erw [highCounts_eq_sum h, p.sy,Finset.sum_singleton]
    rfl
  have eb : actual r.d β (partner r) ⟨p.x,p.hx⟩ = e := by
    unfold actual
    erw [highCounts_eq_sum h,p.sx,Finset.sum_singleton]
    exact h.hA.symm _ _
  unfold actual at ea eb
  dsimp only at ea eb
  unfold test at t
  dsimp only at t
  rw [ea,eb] at t
  simp only [ne_eq,not_true_eq_false,decide_false,Bool.false_or] at t
  obtain ⟨bd,sm⟩ := bounds_edge h (pivot r) (partner r) p.ne e rfl
  rw [Fin.sum_univ_def] at sm
  let xs := highCounts (qm := r.d.model) β (rootCells r.d.model) (pivot r)
  let ys := highCounts (qm := r.d.model) β (rootCells r.d.model) (partner r)
  have bd' (j : J r.d) : low r xs ys e j ≤ overlap r.d β (pivot r) (partner r) j ∧
      overlap r.d β (pivot r) (partner r) j ≤ high r xs ys e j := bd j
  obtain ⟨z,hz,hall⟩ := scan_sound (low r xs ys e) (high r xs ys e) (same r xs ys) (overlap r.d β (pivot r) (partner r))
    (fun j => ⟨(le_max_left _ _).trans (bd' j).1,bd' j⟩) _ _ _ sm t
  have he (j : J r.d) := hall j (List.mem_finRange j)
  simp only [same,decide_eq_true_eq] at he
  obtain ⟨β',h',hx,hy⟩ := transport h (pivot r) (partner r) z.1 z.2 p.ux p.uy
    (fun j => (he j).1) (fun j => (he j).2.1) (fun j => (he j).2.2)
  exact no_normal (s z (List.mem_flatten.mpr ⟨k,hk,hz⟩)) h' hx hy

#print axioms closed

end Grid

end Five.Dual
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
