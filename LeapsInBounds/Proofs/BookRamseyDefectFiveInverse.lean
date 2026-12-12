module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveLinear

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

/- Invert the degree and pair equations. The empty fibre charges
one slot for a triple, three for a quadruple, and six for the full mask. -/
set_option maxHeartbeats 4000000 in
theorem inverse (n : Hist) {u0 u1 u2 u3 u4 c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 s0 s1 s2 s3 s4 : ℤ} (h : Linear n u0 u1 u2 u3 u4 c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 s0 s1 s2 s3 s4) :
    ∃ y01 y02 y03 y04 y12 y13 y14 y23 y24 y34 : ℤ,
  0 ≤ y01 ∧
  0 ≤ y02 ∧
  0 ≤ y03 ∧
  0 ≤ y04 ∧
  0 ≤ y12 ∧
  0 ≤ y13 ∧
  0 ≤ y14 ∧
  0 ≤ y23 ∧
  0 ≤ y24 ∧
  0 ≤ y34 ∧
  y01 + y02 + y03 + y04 ≤ s0 ∧
  y01 + y12 + y13 + y14 ≤ s1 ∧
  y02 + y12 + y23 + y24 ≤ s2 ∧
  y03 + y13 + y23 + y34 ≤ s3 ∧
  y04 + y14 + y24 + y34 ≤ s4 ∧
  n 0 = 20 - (u0 + u1 + u2 + u3 + u4) + (c01 + c02 + c03 + c04 + c12 + c13 + c14 + c23 + c24 + c34) - (y01 + y02 + y03 + y04 + y12 + y13 + y14 + y23 + y24 + y34) - (n 7 + n 11 + n 13 + n 14 + n 19 + n 21 + n 22 + n 25 + n 26 + n 28) - 3 * (n 15 + n 23 + n 27 + n 29 + n 30) - 6 * n 31 ∧
  n 1 = u0 - (c01 + c02 + c03 + c04) + (y01 + y02 + y03 + y04) + (n 7 + n 11 + n 13 + n 19 + n 21 + n 25) + 2 * (n 15 + n 23 + n 27 + n 29) + 3 * n 31 ∧
  n 2 = u1 - (c01 + c12 + c13 + c14) + (y01 + y12 + y13 + y14) + (n 7 + n 11 + n 14 + n 19 + n 22 + n 26) + 2 * (n 15 + n 23 + n 27 + n 30) + 3 * n 31 ∧
  n 3 = c01 - y01 - (n 7 + n 11 + n 19 + n 15 + n 23 + n 27 + n 31) ∧
  n 4 = u2 - (c02 + c12 + c23 + c24) + (y02 + y12 + y23 + y24) + (n 7 + n 13 + n 14 + n 21 + n 22 + n 28) + 2 * (n 15 + n 23 + n 29 + n 30) + 3 * n 31 ∧
  n 5 = c02 - y02 - (n 7 + n 13 + n 21 + n 15 + n 23 + n 29 + n 31) ∧
  n 6 = c12 - y12 - (n 7 + n 14 + n 22 + n 15 + n 23 + n 30 + n 31) ∧
  n 8 = u3 - (c03 + c13 + c23 + c34) + (y03 + y13 + y23 + y34) + (n 11 + n 13 + n 14 + n 25 + n 26 + n 28) + 2 * (n 15 + n 27 + n 29 + n 30) + 3 * n 31 ∧
  n 9 = c03 - y03 - (n 11 + n 13 + n 25 + n 15 + n 27 + n 29 + n 31) ∧
  n 10 = c13 - y13 - (n 11 + n 14 + n 26 + n 15 + n 27 + n 30 + n 31) ∧
  n 12 = c23 - y23 - (n 13 + n 14 + n 28 + n 15 + n 29 + n 30 + n 31) ∧
  n 16 = u4 - (c04 + c14 + c24 + c34) + (y04 + y14 + y24 + y34) + (n 19 + n 21 + n 22 + n 25 + n 26 + n 28) + 2 * (n 23 + n 27 + n 29 + n 30) + 3 * n 31 ∧
  n 17 = c04 - y04 - (n 19 + n 21 + n 25 + n 23 + n 27 + n 29 + n 31) ∧
  n 18 = c14 - y14 - (n 19 + n 22 + n 26 + n 23 + n 27 + n 30 + n 31) ∧
  n 20 = c24 - y24 - (n 21 + n 22 + n 28 + n 23 + n 29 + n 30 + n 31) ∧
  n 24 = c34 - y34 - (n 25 + n 26 + n 28 + n 27 + n 29 + n 30 + n 31) := by
  obtain ⟨y01,y02,y03,y04,y12,y13,y14,y23,y24,y34,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30⟩ := h
  refine ⟨y01,y02,y03,y04,y12,y13,y14,y23,y24,y34,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14, ?_⟩
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  omega

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five
