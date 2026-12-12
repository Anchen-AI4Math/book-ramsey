module
public import LeapsInBounds.Proofs.BookRamseyDefectTripleCounts
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Positions

theorem edge0 (n : Profile) : pairCt n 0 1 = n 0 + n 6 := by
  unfold pairCt
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 1 + (n 1 * 0 + (n 2 * 0 + (n 3 * 0 + (n 4 * 0 + (n 5 * 0 + (n 6 * 1 + (n 7 * 0 + (n 8 * 0 + (n 9 * 0 + (n 10 * 0 + (n 11 * 0 + (n 12 * 0 + (n 13 * 0))))))))))))) = _
  ring

theorem edge1 (n : Profile) : pairCt n 1 2 = n 1 + n 7 := by
  unfold pairCt
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 0 + (n 1 * 1 + (n 2 * 0 + (n 3 * 0 + (n 4 * 0 + (n 5 * 0 + (n 6 * 0 + (n 7 * 1 + (n 8 * 0 + (n 9 * 0 + (n 10 * 0 + (n 11 * 0 + (n 12 * 0 + (n 13 * 0))))))))))))) = _
  ring

theorem edge2 (n : Profile) : pairCt n 2 3 = n 2 + n 8 := by
  unfold pairCt
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 0 + (n 1 * 0 + (n 2 * 1 + (n 3 * 0 + (n 4 * 0 + (n 5 * 0 + (n 6 * 0 + (n 7 * 0 + (n 8 * 1 + (n 9 * 0 + (n 10 * 0 + (n 11 * 0 + (n 12 * 0 + (n 13 * 0))))))))))))) = _
  ring

theorem edge3 (n : Profile) : pairCt n 3 4 = n 3 + n 9 := by
  unfold pairCt
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 0 + (n 1 * 0 + (n 2 * 0 + (n 3 * 1 + (n 4 * 0 + (n 5 * 0 + (n 6 * 0 + (n 7 * 0 + (n 8 * 0 + (n 9 * 1 + (n 10 * 0 + (n 11 * 0 + (n 12 * 0 + (n 13 * 0))))))))))))) = _
  ring

theorem edge4 (n : Profile) : pairCt n 4 5 = n 4 + n 10 := by
  unfold pairCt
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 0 + (n 1 * 0 + (n 2 * 0 + (n 3 * 0 + (n 4 * 1 + (n 5 * 0 + (n 6 * 0 + (n 7 * 0 + (n 8 * 0 + (n 9 * 0 + (n 10 * 1 + (n 11 * 0 + (n 12 * 0 + (n 13 * 0))))))))))))) = _
  ring

theorem edge5 (n : Profile) : pairCt n 5 0 = n 5 + n 11 := by
  unfold pairCt
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 0 + (n 1 * 0 + (n 2 * 0 + (n 3 * 0 + (n 4 * 0 + (n 5 * 1 + (n 6 * 0 + (n 7 * 0 + (n 8 * 0 + (n 9 * 0 + (n 10 * 0 + (n 11 * 1 + (n 12 * 0 + (n 13 * 0))))))))))))) = _
  ring

theorem line0 (n : Profile) : lineCt n 0 = n 0 + n 3 + n 5 + n 6 + n 8 + n 11 + n 12 := by
  unfold lineCt
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 1 + (n 1 * 0 + (n 2 * 0 + (n 3 * 1 + (n 4 * 0 + (n 5 * 1 + (n 6 * 1 + (n 7 * 0 + (n 8 * 1 + (n 9 * 0 + (n 10 * 0 + (n 11 * 1 + (n 12 * 1 + (n 13 * 0))))))))))))) = _
  ring

theorem line1 (n : Profile) : lineCt n 1 = n 0 + n 1 + n 4 + n 6 + n 7 + n 9 + n 13 := by
  unfold lineCt
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change n 0 * 1 + (n 1 * 1 + (n 2 * 0 + (n 3 * 0 + (n 4 * 1 + (n 5 * 0 + (n 6 * 1 + (n 7 * 1 + (n 8 * 0 + (n 9 * 1 + (n 10 * 0 + (n 11 * 0 + (n 12 * 0 + (n 13 * 1))))))))))))) = _
  ring

abbrev Word := I → Fin 3

def up (a : Fin 3) : ℤ := if a = 1 then 1 else 0
def down (a : Fin 3) : ℤ := if a = 2 then 1 else 0

def decode (w : Word) : Profile :=
  ![up (w 0), up (w 1), up (w 2), up (w 3), up (w 4), up (w 5), down (w 0), down (w 1), down (w 2), down (w 3), down (w 4), down (w 5),
    3 - (up (w 0) + up (w 3) + up (w 5) + down (w 0) + down (w 2) + down (w 5)),
    3 - (up (w 0) + up (w 1) + up (w 4) + down (w 0) + down (w 1) + down (w 3))]

theorem digit {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 1) :
    ∃ c : Fin 3, x = up c ∧ y = down c := by
  by_cases h1 : x = 1
  · exact ⟨1,h1,show y = 0 by omega⟩
  by_cases h2 : y = 1
  · exact ⟨2,show x = 0 by omega,h2⟩
  exact ⟨0,show x = 0 by omega, show y = 0 by omega⟩

theorem reconstruct {n : Profile} (h : Counts n) : ∃ w : Word, n = decode w := by
  have b0 := h.pair 0 1 (by decide)
  rw [edge0,show target 0 1 = 1 by decide +kernel] at b0
  obtain ⟨w0,x0,y0⟩ := digit (h.nn 0) (h.nn 6) b0
  have b1 := h.pair 1 2 (by decide)
  rw [edge1,show target 1 2 = 1 by decide +kernel] at b1
  obtain ⟨w1,x1,y1⟩ := digit (h.nn 1) (h.nn 7) b1
  have b2 := h.pair 2 3 (by decide)
  rw [edge2,show target 2 3 = 1 by decide +kernel] at b2
  obtain ⟨w2,x2,y2⟩ := digit (h.nn 2) (h.nn 8) b2
  have b3 := h.pair 3 4 (by decide)
  rw [edge3,show target 3 4 = 1 by decide +kernel] at b3
  obtain ⟨w3,x3,y3⟩ := digit (h.nn 3) (h.nn 9) b3
  have b4 := h.pair 4 5 (by decide)
  rw [edge4,show target 4 5 = 1 by decide +kernel] at b4
  obtain ⟨w4,x4,y4⟩ := digit (h.nn 4) (h.nn 10) b4
  have b5 := h.pair 5 0 (by decide)
  rw [edge5,show target 5 0 = 1 by decide +kernel] at b5
  obtain ⟨w5,x5,y5⟩ := digit (h.nn 5) (h.nn 11) b5
  let w : Word := ![w0,w1,w2,w3,w4,w5]
  refine ⟨w,?_⟩
  have h₀ := h.line 0
  have h₁ := h.line 1
  rw [line0] at h₀
  rw [line1] at h₁
  funext j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by revert j; decide +kernel
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact x0
  · exact x1
  · exact x2
  · exact x3
  · exact x4
  · exact x5
  · exact y0
  · exact y1
  · exact y2
  · exact y3
  · exact y4
  · exact y5
  · change n 12 = 3 - (up w0 + up w3 + up w5 + down w0 + down w2 + down w5)
    omega
  · change n 13 = 3 - (up w0 + up w1 + up w4 + down w0 + down w1 + down w3)
    omega

end Positions
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.TripleAnchor
