module

public import LeapsInBounds.Proofs.BookRamseyDefectFiveInverse

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

def hist (n : Hist) := [n 0,n 1,n 2,n 3,n 4,n 5,n 6,n 7,n 8,n 9,n 10,n 11,n 12,n 13,n 14,n 15,n 16,n 17,n 18,n 19,n 20,n 21,n 22,n 23,n 24,n 25,n 26,n 27,n 28,n 29,n 30,n 31]

def quad (w : Fin 6) (i : ℕ) : ℤ := if w.val = i then 1 else 0
def digit (b : Bool) : ℤ := if b then 1 else 0

theorem quad_cover (a b c d e : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hle : a+b+c+d+e ≤ 1) :
    ∃ w : Fin 6, a = quad w 1 ∧ b = quad w 2 ∧ c = quad w 3 ∧
      d = quad w 4 ∧ e = quad w 5 := by
  by_cases h0 : 0 < a
  · refine ⟨1, ?_⟩; norm_num [quad]; omega
  by_cases h1 : 0 < b
  · refine ⟨2, ?_⟩; norm_num [quad]; omega
  by_cases h2 : 0 < c
  · refine ⟨3, ?_⟩; norm_num [quad]; omega
  by_cases h3 : 0 < d
  · refine ⟨4, ?_⟩; norm_num [quad]; omega
  by_cases h4 : 0 < e
  · refine ⟨5, ?_⟩; norm_num [quad]; omega
  refine ⟨0, ?_⟩; norm_num [quad]; omega

theorem digit_cover {x : ℤ} (h : 0 ≤ x) (hu : x ≤ 1) : x = digit (decide (x = 1)) := by
  unfold digit; split <;> simp_all only [decide_eq_true_eq] <;> omega


end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Five
