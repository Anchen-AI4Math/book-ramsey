module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveShape

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

def vec3 (y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool) (w : Fin 6) : List ℤ :=
  [20 - (4 + 5 + 5 + 6 + 6) + (0 + 0 + 1 + 1 + 1 + 0 + 1 + 1 + 0 + 1) - (0 + 0 + 0 + 0 + (digit y) + 0 + 0 + 0 + 0 + 0) - ((digit b7) + (digit b11) + (digit b13) + (digit b14) + (digit b19) + (digit b21) + (digit b22) + (digit b25) + (digit b26) + (digit b28)) - 3 * ((quad w 1) + (quad w 2) + (quad w 3) + (quad w 4) + (quad w 5)) - 6 * 0,
   4 - (0 + 0 + 1 + 1) + (0 + 0 + 0 + 0) + ((digit b7) + (digit b11) + (digit b13) + (digit b19) + (digit b21) + (digit b25)) + 2 * ((quad w 1) + (quad w 2) + (quad w 3) + (quad w 4)) + 3 * 0,
   5 - (0 + 1 + 0 + 1) + (0 + (digit y) + 0 + 0) + ((digit b7) + (digit b11) + (digit b14) + (digit b19) + (digit b22) + (digit b26)) + 2 * ((quad w 1) + (quad w 2) + (quad w 3) + (quad w 5)) + 3 * 0,
   0 - 0 - ((digit b7) + (digit b11) + (digit b19) + (quad w 1) + (quad w 2) + (quad w 3) + 0),
   5 - (0 + 1 + 1 + 0) + (0 + (digit y) + 0 + 0) + ((digit b7) + (digit b13) + (digit b14) + (digit b21) + (digit b22) + (digit b28)) + 2 * ((quad w 1) + (quad w 2) + (quad w 4) + (quad w 5)) + 3 * 0,
   0 - 0 - ((digit b7) + (digit b13) + (digit b21) + (quad w 1) + (quad w 2) + (quad w 4) + 0),
   1 - (digit y) - ((digit b7) + (digit b14) + (digit b22) + (quad w 1) + (quad w 2) + (quad w 5) + 0),
   (digit b7),
   6 - (1 + 0 + 1 + 1) + (0 + 0 + 0 + 0) + ((digit b11) + (digit b13) + (digit b14) + (digit b25) + (digit b26) + (digit b28)) + 2 * ((quad w 1) + (quad w 3) + (quad w 4) + (quad w 5)) + 3 * 0,
   1 - 0 - ((digit b11) + (digit b13) + (digit b25) + (quad w 1) + (quad w 3) + (quad w 4) + 0),
   0 - 0 - ((digit b11) + (digit b14) + (digit b26) + (quad w 1) + (quad w 3) + (quad w 5) + 0),
   (digit b11),
   1 - 0 - ((digit b13) + (digit b14) + (digit b28) + (quad w 1) + (quad w 4) + (quad w 5) + 0),
   (digit b13),
   (digit b14),
   (quad w 1),
   6 - (1 + 1 + 0 + 1) + (0 + 0 + 0 + 0) + ((digit b19) + (digit b21) + (digit b22) + (digit b25) + (digit b26) + (digit b28)) + 2 * ((quad w 2) + (quad w 3) + (quad w 4) + (quad w 5)) + 3 * 0,
   1 - 0 - ((digit b19) + (digit b21) + (digit b25) + (quad w 2) + (quad w 3) + (quad w 4) + 0),
   1 - 0 - ((digit b19) + (digit b22) + (digit b26) + (quad w 2) + (quad w 3) + (quad w 5) + 0),
   (digit b19),
   0 - 0 - ((digit b21) + (digit b22) + (digit b28) + (quad w 2) + (quad w 4) + (quad w 5) + 0),
   (digit b21),
   (digit b22),
   (quad w 2),
   1 - 0 - ((digit b25) + (digit b26) + (digit b28) + (quad w 3) + (quad w 4) + (quad w 5) + 0),
   (digit b25),
   (digit b26),
   (quad w 3),
   (digit b28),
   (quad w 4),
   (quad w 5),
   0]

set_option maxHeartbeats 6000000 in
theorem shape3 (n : Hist) (hn : ∀ t, 0 ≤ n t)
    (h : Constraints low[3] n) :
    ∃ y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool, ∃ w : Fin 6, hist n = vec3 y b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 w := by
  change Linear n 4 5 5 6 6 0 0 1 1 1 0 1 1 0 1 4 2 2 0 0 at h
  obtain ⟨y01,y02,y03,y04,y12,y13,y14,y23,y24,y34,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30⟩ := inverse n h
  have a0 := hn 0
  have a3 := hn 3
  have a5 := hn 5
  have a6 := hn 6
  have a7 := hn 7
  have a9 := hn 9
  have a10 := hn 10
  have a11 := hn 11
  have a12 := hn 12
  have a13 := hn 13
  have a14 := hn 14
  have a15 := hn 15
  have a17 := hn 17
  have a18 := hn 18
  have a19 := hn 19
  have a20 := hn 20
  have a21 := hn 21
  have a22 := hn 22
  have a23 := hn 23
  have a24 := hn 24
  have a25 := hn 25
  have a26 := hn 26
  have a27 := hn 27
  have a28 := hn 28
  have a29 := hn 29
  have a30 := hn 30
  have a31 := hn 31
  have nz : n 31 = 0 := by clear * - h15 a0 a31 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 a15 a23 a27 a29 a30 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega
  have one : n 15 + n 23 + n 27 + n 29 + n 30 ≤ 1 := by clear * - h15 a0 a31 a7 a11 a13 a14 a19 a21 a22 a25 a26 a28 a15 a23 a27 a29 a30 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega
  have py01 : y01 = 0 := by clear * - h18 a3 a7 a11 a19 a15 a23 a27 a31 h0; omega
  have py02 : y02 = 0 := by clear * - h20 a5 a7 a13 a21 a15 a23 a29 a31 h1; omega
  have py03 : y03 = 0 := by clear * - h13 h2 h5 h7 h9; omega
  have py04 : y04 = 0 := by clear * - h14 h3 h6 h8 h9; omega
  obtain ⟨by12, py12⟩ : ∃ b, y12 = digit b := ⟨_, digit_cover h4 (by clear * - h21 a6 a7 a14 a22 a15 a23 a30 a31; omega)⟩
  have py13 : y13 = 0 := by clear * - h24 a10 a11 a14 a26 a15 a27 a30 a31 h5; omega
  have py14 : y14 = 0 := by clear * - h14 h3 h6 h8 h9; omega
  have py23 : y23 = 0 := by clear * - h13 h2 h5 h7 h9; omega
  have py24 : y24 = 0 := by clear * - h29 a20 a21 a22 a28 a23 a29 a30 a31 h8; omega
  have py34 : y34 = 0 := by clear * - h13 h2 h5 h7 h9; omega
  obtain ⟨b7, p7⟩ : ∃ b, n 7 = digit b := ⟨_, digit_cover a7 (by clear * - h18 a3 a7 a11 a19 a15 a23 a27 a31 h0; omega)⟩
  obtain ⟨b11, p11⟩ : ∃ b, n 11 = digit b := ⟨_, digit_cover a11 (by clear * - h18 a3 a7 a11 a19 a15 a23 a27 a31 h0; omega)⟩
  obtain ⟨b13, p13⟩ : ∃ b, n 13 = digit b := ⟨_, digit_cover a13 (by clear * - h20 a5 a7 a13 a21 a15 a23 a29 a31 h1; omega)⟩
  obtain ⟨b14, p14⟩ : ∃ b, n 14 = digit b := ⟨_, digit_cover a14 (by clear * - h21 a6 a7 a14 a22 a15 a23 a30 a31 h4; omega)⟩
  obtain ⟨b19, p19⟩ : ∃ b, n 19 = digit b := ⟨_, digit_cover a19 (by clear * - h18 a3 a7 a11 a19 a15 a23 a27 a31 h0; omega)⟩
  obtain ⟨b21, p21⟩ : ∃ b, n 21 = digit b := ⟨_, digit_cover a21 (by clear * - h20 a5 a7 a13 a21 a15 a23 a29 a31 h1; omega)⟩
  obtain ⟨b22, p22⟩ : ∃ b, n 22 = digit b := ⟨_, digit_cover a22 (by clear * - h21 a6 a7 a14 a22 a15 a23 a30 a31 h4; omega)⟩
  obtain ⟨b25, p25⟩ : ∃ b, n 25 = digit b := ⟨_, digit_cover a25 (by clear * - h23 a9 a11 a13 a25 a15 a27 a29 a31 h2; omega)⟩
  obtain ⟨b26, p26⟩ : ∃ b, n 26 = digit b := ⟨_, digit_cover a26 (by clear * - h24 a10 a11 a14 a26 a15 a27 a30 a31 h5; omega)⟩
  obtain ⟨b28, p28⟩ : ∃ b, n 28 = digit b := ⟨_, digit_cover a28 (by clear * - h25 a12 a13 a14 a28 a15 a29 a30 a31 h7; omega)⟩
  obtain ⟨w,p15,p23,p27,p29,p30⟩ := quad_cover (n 15) (n 23) (n 27) (n 29) (n 30) a15 a23 a27 a29 a30 one
  refine ⟨by12,b7,b11,b13,b14,b19,b21,b22,b25,b26,b28, w, ?_⟩
  unfold hist
  simp only [h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,nz,py01,py02,py03,py04,py12,py13,py14,py23,py24,py34,p7,p11,p13,p14,p19,p21,p22,p25,p26,p28,p15,p23,p27,p29,p30,vec3]


end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five
