module
public import LeapsInBounds.Proofs.BookRamseyDefectDualNormal
public import LeapsInBounds.Proofs.BookRamseyDefectDuoTransport
public import LeapsInBounds.Proofs.WeightedEdgeCover
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Dual
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096


open WeightedEdgeCover


namespace Grid
open Duo

abbrev Key := ℕ × ℕ
abbrev Trees := List (Key × CertTree)
def valid (r : Layout) (trees : Trees) : Bool :=
  trees.all fun t => decide (fields r t.1.1 t.1.2) && tested r t.1.1 t.1.2 t.2
def solved (r : Layout) (ks : List Key) := ∀ z ∈ ks, refuted r z.1 z.2

theorem solved_of_valid {r : Layout} {trees : Trees} (ok : valid r trees = true) :
    solved r (trees.map Prod.fst) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  unfold valid at ok
  have test := List.all_eq_true.mp ok t ht
  rw [Bool.and_eq_true] at test
  obtain ⟨hf,hc⟩ := test
  exact ⟨of_decide_eq_true hf,t.2,hc⟩

theorem join {r : Layout} {ks ls : List Key} (h : solved r ks) (g : solved r ls) :
    solved r (ks ++ ls) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (h z) (g z)

variable {α : Type}

def scan (lo hi : α → ℤ) (matchesAt : α → ℤ → Key → Bool) :
    List α → ℤ → List Key → Bool
  | [], _, ks => !ks.isEmpty
  | j::js, cap, ks =>
    (List.range ((min cap (hi j)).toNat + 1)).all fun k =>
      decide ((k : ℤ) < lo j) ||
        scan lo hi matchesAt js (cap - k) (ks.filter (matchesAt j k))

theorem scan_sound (lo hi : α → ℤ) (matchesAt : α → ℤ → Key → Bool)
    (u : α → ℤ) (bd : ∀ j, 0 ≤ u j ∧ lo j ≤ u j ∧ u j ≤ hi j)
    (js : List α) (cap : ℤ) (ks : List Key)
    (sm : (js.map u).sum ≤ cap) (ok : scan lo hi matchesAt js cap ks = true) :
    ∃ z ∈ ks, ∀ j ∈ js, matchesAt j (u j) z = true := by
  induction js generalizing cap ks with
  | nil =>
    cases ks with
    | nil => simp [scan] at ok
    | cons z zs => exact ⟨z,by simp,by simp⟩
  | cons j js ih =>
    have nn : 0 ≤ (js.map u).sum := List.sum_nonneg fun t ht => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      exact (bd i).1
    simp only [List.map_cons,List.sum_cons] at sm
    obtain ⟨n,l,h⟩ := bd j
    have hj : (u j).toNat ∈ List.range ((min cap (hi j)).toNat + 1) :=
      List.mem_range.mpr (by omega)
    rw [scan] at ok
    have hit := List.all_eq_true.mp ok (u j).toNat hj
    simp only [Int.toNat_of_nonneg n,Bool.or_eq_true,decide_eq_true_eq] at hit
    obtain ⟨z,hz,hall⟩ := ih (cap-u j) _ (by omega) (hit.resolve_left (not_lt_of_ge l))
    obtain ⟨hz,he⟩ := List.mem_filter.mp hz
    refine ⟨z,hz,fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl|h'
    · exact he
    · exact hall i h'

end Grid

end Five.Dual
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
