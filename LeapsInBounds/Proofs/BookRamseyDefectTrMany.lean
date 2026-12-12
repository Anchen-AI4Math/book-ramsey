module
public import LeapsInBounds.Proofs.BookRamseyDefectTrPresence
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort
open LeapsInBounds.Proofs.IncidenceCuts
open Duel
variable {r d : Mat} {k : Form} {t : Block} (s : Layout r k) (h : Frame r d)

def Good (L : Finset ℕ) (a : ℕ) : Prop :=
  (∀ z ∈ L, a.testBit z = true) ∧
  ∀ z ∈ L, ∀ w ∈ L, z ≠ w → diff (read z) (read w) = true

instance (L : Finset ℕ) (a : ℕ) : Decidable (Good L a) := by unfold Good; infer_instance

theorem charge {a : ℕ} {L : Finset ℕ} (hg : Good L a) (hs : Fits (present s) a 0)
    (f : V → ℤ) (g : Trace → ℤ) (hf : ∀ x ∈ S, 0 ≤ f x)
    (hh : ∀ x w, s.reads x w → g w = f x) :
    (∑ z ∈ L, g (read z)) ≤ ∑ x ∈ S, f x := by
  classical
  have ht (z) (hz : z ∈ L) := (seen s z).mp (hs.1 _ (hg.1 z hz))
  letI : Nonempty V := ⟨X⟩
  choose! b hb using ht
  have inj : Set.InjOn b L := by
    intro x hx y hy he
    by_contra hn
    have h1 := hb x hx
    rw [he] at h1
    have eq := same s h1 (hb y hy)
    have bad := hg.2 x hx y hy hn
    simp [eq,diff] at bad
  have sub : L.image b ⊆ S := Finset.image_subset_iff.mpr fun z hz => bandSing (hb z hz).1
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f := f) sub (fun x hx _ => hf x hx)
  rw [Finset.sum_image inj] at hu
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun z hz => hh _ _ (hb z hz))) hu

def spent (k : Form) (t : Block) (u : Finset Slot) (v : Finset Pivot) (q : ℤ) :=
  (∑ x, residual q (valECol k t u v x)) + ∑ i, residual q (valPCol k u v i)

include h in
theorem manyCut (he : s.block = t) (L : Finset ℕ) (u : Finset Slot) (v : Finset Pivot)
    (q : ℤ) {a : ℕ} (ok : Good L a ∧
      momentCap (u.card + (v.card : ℤ)) v.card q <
        spent k t u v q + ∑ z ∈ L, residual q ((read z).score u v)) :
    Cut (present s) a 0 := by
  subst t
  intro hs
  have aux : ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by decide +kernel
  obtain ⟨x,hx,y,hy,hn⟩ := aux
  have ht := h.weighted_moment (s.safe u v) hx hy hn (a := 0) (b := 0) le_rfl le_rfl q
  simp only [weighted,Triad.cap,zero_mul,mul_zero,add_zero] at ht
  have hu := charge s ok.1 hs (fun x => residual q (bundle r (s.choose u v) x))
    (fun w => residual q (w.score u v)) (fun _ _ => residual_nn _ _) (by
      intro x w hw
      rw [s.bS h u v (bandSing hw.1) w.c,hw.2])
  change (∑ z, residual q (bundle r (s.choose u v) z)) ≤ _ at ht
  rw [partition,s.sumE,s.sumP,s.size,s.flags] at ht
  simp_rw [s.bE,s.bP h] at ht
  unfold momentCap at ok
  exact ok.2.not_ge (le_trans (add_le_add_right hu _) ht)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort
