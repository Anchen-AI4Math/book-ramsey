module
public import LeapsInBounds.Proofs.BookRamseyDefectTrClasses
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

theorem slot0 (n : Levels) : size n 0 = n 1 + n 3 + n 5 + n 7 := by
  unfold size
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 0 + (n 1 * 1 + (n 2 * 0 + (n 3 * 1 + (n 4 * 0 + (n 5 * 1 + (n 6 * 0 + (n 7 * 1))))))) = _
  ring

theorem slot1 (n : Levels) : size n 1 = n 2 + n 3 + n 6 + n 7 := by
  unfold size
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 0 + (n 1 * 0 + (n 2 * 1 + (n 3 * 1 + (n 4 * 0 + (n 5 * 0 + (n 6 * 1 + (n 7 * 1))))))) = _
  ring

theorem slot2 (n : Levels) : size n 2 = n 4 + n 5 + n 6 + n 7 := by
  unfold size
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 0 + (n 1 * 0 + (n 2 * 0 + (n 3 * 0 + (n 4 * 1 + (n 5 * 1 + (n 6 * 1 + (n 7 * 1))))))) = _
  ring

theorem slot3 (n : Levels) : cross n 0 1 = n 3 + n 7 := by
  unfold cross
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 0 + (n 1 * 0 + (n 2 * 0 + (n 3 * 1 + (n 4 * 0 + (n 5 * 0 + (n 6 * 0 + (n 7 * 1))))))) = _
  ring

theorem slot4 (n : Levels) : cross n 0 2 = n 5 + n 7 := by
  unfold cross
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 0 + (n 1 * 0 + (n 2 * 0 + (n 3 * 0 + (n 4 * 0 + (n 5 * 1 + (n 6 * 0 + (n 7 * 1))))))) = _
  ring

theorem slot5 (n : Levels) : cross n 1 2 = n 6 + n 7 := by
  unfold cross
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 0 + (n 1 * 0 + (n 2 * 0 + (n 3 * 0 + (n 4 * 0 + (n 5 * 0 + (n 6 * 1 + (n 7 * 1))))))) = _
  ring

theorem pick {a : ℤ} (k : ℤ) (hk : k ≤ a ∧ a ≤ k+2) :
    ∃ b : Fin 3, a = (b.val : ℤ)+k := by
  exact ⟨⟨(a-k).toNat,by omega⟩,by simp;omega⟩

set_option maxHeartbeats 1200000 in
theorem Limits.classified {n : Levels} (h : Limits n) : ∃ k d, n = target k d := by
  have h₀ := h.total
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h₀
  change n 0 + (n 1 + (n 2 + (n 3 + (n 4 + (n 5 + (n 6 + (n 7))))))) = 7 at h₀
  have e0 := h.nn 0
  have e1 := h.nn 1
  have e2 := h.nn 2
  have e3 := h.nn 3
  have e4 := h.nn 4
  have e5 := h.nn 5
  have e6 := h.nn 6
  have e7 := h.nn 7
  have h0 := h.four 0
  rw [slot0] at h0
  have h1 := h.four 1
  rw [slot1] at h1
  have h2 := h.four 2
  rw [slot2] at h2
  have h3 := h.share 0 1 (by decide)
  rw [slot3] at h3
  have h4 := h.share 0 2 (by decide)
  rw [slot4] at h4
  have h5 := h.share 1 2 (by decide)
  rw [slot5] at h5
  obtain ⟨a,ha⟩ := pick (a := n 1 + n 3 + n 5 + n 7) 4 (by omega)
  obtain ⟨b,hb⟩ := pick (a := n 2 + n 3 + n 6 + n 7) 4 (by omega)
  obtain ⟨c,hc⟩ := pick (a := n 4 + n 5 + n 6 + n 7) 4 (by omega)
  obtain ⟨u,hu⟩ := pick (a := n 3 + n 7) 1 (by omega)
  obtain ⟨v,hv⟩ := pick (a := n 5 + n 7) 1 (by omega)
  obtain ⟨w,hw⟩ := pick (a := n 6 + n 7) 1 (by omega)
  let z : Fin 4 := ⟨(n 7).toNat,by omega⟩
  have hz : (z.val : ℤ) = n 7 := by unfold z;simp;omega
  have he : n = code a b c u v w z := by
    funext i
    have hm : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by revert i; decide +kernel
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change n 0 = 7+((u.val : ℤ)+1)+((v.val : ℤ)+1)+((w.val : ℤ)+1)-((a.val : ℤ)+4)-((b.val : ℤ)+4)-((c.val : ℤ)+4)-((z.val : ℤ))
      omega
    · change n 1 = ((a.val : ℤ)+4)-((u.val : ℤ)+1)-((v.val : ℤ)+1)+((z.val : ℤ))
      omega
    · change n 2 = ((b.val : ℤ)+4)-((u.val : ℤ)+1)-((w.val : ℤ)+1)+((z.val : ℤ))
      omega
    · change n 3 = ((u.val : ℤ)+1)-((z.val : ℤ))
      omega
    · change n 4 = ((c.val : ℤ)+4)-((v.val : ℤ)+1)-((w.val : ℤ)+1)+((z.val : ℤ))
      omega
    · change n 5 = ((v.val : ℤ)+1)-((z.val : ℤ))
      omega
    · change n 6 = ((w.val : ℤ)+1)-((z.val : ℤ))
      omega
    · change n 7 = ((z.val : ℤ))
      omega
  obtain ⟨k,d,hd⟩ := code_cover a b c u v w z (he ▸ h.nn)
  exact ⟨k,d,he.trans (funext hd)⟩

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
