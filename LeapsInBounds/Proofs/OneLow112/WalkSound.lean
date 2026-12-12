module
public import LeapsInBounds.Proofs.OneLow112.Walk
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Prefix
open LeapsInBounds.Proofs.BookRamseyOneLow112
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem step28 {d : List ℕ} (h : validDeficit28 d = true) (l : isLexMinD8 d = true)
    (p : walk28 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0) (d.getD 24 0) (d.getD 25 0) (d.getD 26 0) (d.getD 27 0) = true) :
    d ∈ surv828 := by
  unfold walk28 at p
  have q := pass (by
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    exact decide_eq_true (incident_weight h 7)
    exact quad h 195 (by decide)
    exact quad h 197 (by decide)
    exact quad h 201 (by decide)
    exact quad h 209 (by decide)
    exact quad h 225 (by decide)
    exact quad h 198 (by decide)
    exact quad h 202 (by decide)
    exact quad h 210 (by decide)
    exact quad h 226 (by decide)
    exact quad h 204 (by decide)
    exact quad h 212 (by decide)
    exact quad h 228 (by decide)
    exact quad h 216 (by decide)
    exact quad h 232 (by decide)
    exact quad h 240 (by decide)
    exact lex h l true 1 28
    exact lex h l true 2 28
    exact lex h l true 3 28
    exact lex h l true 4 28
    exact lex h l true 5 28
    exact lex h l true 6 28
    exact lex h l true 7 28
    exact lex h l false 0 28
    exact lex h l false 1 28
    exact lex h l false 2 28
    exact lex h l false 3 28
    exact lex h l false 4 28
    exact lex h l false 5 28
    exact lex h l false 6 28
    exact lex h l false 7 28
    ) p
  have z : survTree.contains ((List.range 28).map fun k => d.getD k 0) = true := q
  rw [materialize h] at z
  exact BTree.contains_sound z

theorem step27 {d : List ℕ} (h : validDeficit28 d = true) (l : isLexMinD8 d = true)
    (p : walk27 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0) (d.getD 24 0) (d.getD 25 0) (d.getD 26 0) = true) :
    walk28 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0) (d.getD 24 0) (d.getD 25 0) (d.getD 26 0) (d.getD 27 0) = true := by
  unfold walk27 at p
  have q := pass (by
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    exact quad h 163 (by decide)
    exact quad h 165 (by decide)
    exact quad h 169 (by decide)
    exact quad h 177 (by decide)
    exact quad h 166 (by decide)
    exact quad h 170 (by decide)
    exact quad h 178 (by decide)
    exact quad h 172 (by decide)
    exact quad h 180 (by decide)
    exact quad h 184 (by decide)
    exact lex h l true 1 25
    exact lex h l true 2 22
    exact lex h l true 3 18
    exact lex h l true 4 13
    exact lex h l true 5 7
    exact lex h l true 7 6
    exact lex h l false 5 27
    exact lex h l false 6 6
    ) p
  exact last_ok (a := weight d [5, 11, 16, 20, 23, 25]) (c := 1) (x := d.getD 27 0) (f := walk28 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0) (d.getD 24 0) (d.getD 25 0) (d.getD 26 0)) (caps h 27) (finish h 6 [5, 11, 16, 20, 23, 25] 27 rfl) q

theorem step26 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk26 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0) (d.getD 24 0) (d.getD 25 0) = true) :
    walk27 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0) (d.getD 24 0) (d.getD 25 0) (d.getD 26 0) = true := by
  unfold walk26 at p
  have q := pass (by
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    exact quad h 99 (by decide)
    exact quad h 101 (by decide)
    exact quad h 105 (by decide)
    exact quad h 113 (by decide)
    exact quad h 102 (by decide)
    exact quad h 106 (by decide)
    exact quad h 114 (by decide)
    exact quad h 108 (by decide)
    exact quad h 116 (by decide)
    exact quad h 120 (by decide)
    ) p
  exact last_ok (a := weight d [4, 10, 15, 19, 22, 25]) (c := 2) (x := d.getD 26 0) (f := walk27 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0) (d.getD 24 0) (d.getD 25 0)) (caps h 26) (finish h 5 [4, 10, 15, 19, 22, 25] 26 rfl) q

theorem step25 {d : List ℕ} (h : validDeficit28 d = true) (l : isLexMinD8 d = true)
    (p : walk25 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0) (d.getD 24 0) = true) :
    walk26 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0) (d.getD 24 0) (d.getD 25 0) = true := by
  unfold walk25 at p
  have q := pass (by
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    exact quad h 147 (by decide)
    exact quad h 149 (by decide)
    exact quad h 153 (by decide)
    exact quad h 150 (by decide)
    exact quad h 154 (by decide)
    exact quad h 156 (by decide)
    exact lex h l true 1 22
    exact lex h l true 2 18
    exact lex h l true 3 13
    exact lex h l true 4 7
    exact lex h l true 7 5
    exact lex h l false 4 25
    exact lex h l false 5 5
    ) p
  exact next_ok (a := weight d [4, 10, 15, 19, 22]) (b := weight d [5, 11, 16, 20, 23]) (c := 1) (x := d.getD 25 0) (f := walk26 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0) (d.getD 24 0)) (caps h 25) (by decide) (degree h 5 [4, 10, 15, 19, 22] 25 [26] rfl) (degree h 6 [5, 11, 16, 20, 23] 25 [27] rfl) q

theorem step24 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk24 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0) = true) :
    walk25 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0) (d.getD 24 0) = true := by
  unfold walk24 at p
  have q := pass (by
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    exact quad h 83 (by decide)
    exact quad h 85 (by decide)
    exact quad h 89 (by decide)
    exact quad h 86 (by decide)
    exact quad h 90 (by decide)
    exact quad h 92 (by decide)
    ) p
  exact last_ok (a := weight d [3, 9, 14, 18, 22, 23]) (c := 3) (x := d.getD 24 0) (f := walk25 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0)) (caps h 24) (finish h 4 [3, 9, 14, 18, 22, 23] 24 rfl) q

theorem step23 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk23 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) = true) :
    walk24 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) (d.getD 23 0) = true := by
  unfold walk23 at p
  have q := pass (by
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    exact quad h 51 (by decide)
    exact quad h 53 (by decide)
    exact quad h 57 (by decide)
    exact quad h 54 (by decide)
    exact quad h 58 (by decide)
    exact quad h 60 (by decide)
    ) p
  exact next_ok (a := weight d [3, 9, 14, 18, 22]) (b := weight d [5, 11, 16, 20]) (c := 2) (x := d.getD 23 0) (f := walk24 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0)) (caps h 23) (by decide) (degree h 4 [3, 9, 14, 18, 22] 23 [24] rfl) (degree h 6 [5, 11, 16, 20] 23 [25, 27] rfl) q

theorem step22 {d : List ℕ} (h : validDeficit28 d = true) (l : isLexMinD8 d = true)
    (p : walk22 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) = true) :
    walk23 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) (d.getD 22 0) = true := by
  unfold walk22 at p
  have q := pass (by
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    exact quad h 139 (by decide)
    exact quad h 141 (by decide)
    exact quad h 142 (by decide)
    exact lex h l true 1 18
    exact lex h l true 2 13
    exact lex h l true 3 7
    exact lex h l true 7 4
    exact lex h l false 3 22
    exact lex h l false 4 4
    ) p
  exact next_ok (a := weight d [3, 9, 14, 18]) (b := weight d [4, 10, 15, 19]) (c := 1) (x := d.getD 22 0) (f := walk23 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0)) (caps h 22) (by decide) (degree h 4 [3, 9, 14, 18] 22 [23, 24] rfl) (degree h 5 [4, 10, 15, 19] 22 [25, 26] rfl) q

theorem step21 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk21 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) = true) :
    walk22 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) (d.getD 21 0) = true := by
  unfold walk21 at p
  have q := pass (by
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    exact quad h 75 (by decide)
    exact quad h 77 (by decide)
    exact quad h 78 (by decide)
    ) p
  exact last_ok (a := weight d [2, 8, 13, 18, 19, 20]) (c := 3) (x := d.getD 21 0) (f := walk22 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0)) (caps h 21) (finish h 3 [2, 8, 13, 18, 19, 20] 21 rfl) q

theorem step20 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk20 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) = true) :
    walk21 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) (d.getD 20 0) = true := by
  unfold walk20 at p
  have q := pass (by
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    exact quad h 43 (by decide)
    exact quad h 45 (by decide)
    exact quad h 46 (by decide)
    ) p
  exact next_ok (a := weight d [2, 8, 13, 18, 19]) (b := weight d [5, 11, 16]) (c := 3) (x := d.getD 20 0) (f := walk21 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0)) (caps h 20) (by decide) (degree h 3 [2, 8, 13, 18, 19] 20 [21] rfl) (degree h 6 [5, 11, 16] 20 [23, 25, 27] rfl) q

theorem step19 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk19 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) = true) :
    walk20 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) (d.getD 19 0) = true := by
  unfold walk19 at p
  have q := pass (by
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    exact quad h 27 (by decide)
    exact quad h 29 (by decide)
    exact quad h 30 (by decide)
    ) p
  exact next_ok (a := weight d [2, 8, 13, 18]) (b := weight d [4, 10, 15]) (c := 2) (x := d.getD 19 0) (f := walk20 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0)) (caps h 19) (by decide) (degree h 3 [2, 8, 13, 18] 19 [20, 21] rfl) (degree h 5 [4, 10, 15] 19 [22, 25, 26] rfl) q

theorem step18 {d : List ℕ} (h : validDeficit28 d = true) (l : isLexMinD8 d = true)
    (p : walk18 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) = true) :
    walk19 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) (d.getD 18 0) = true := by
  unfold walk18 at p
  have q := pass (by
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    exact quad h 135 (by decide)
    exact lex h l true 1 13
    exact lex h l true 2 7
    exact lex h l true 7 3
    exact lex h l false 2 18
    exact lex h l false 3 3
    ) p
  exact next_ok (a := weight d [2, 8, 13]) (b := weight d [3, 9, 14]) (c := 1) (x := d.getD 18 0) (f := walk19 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0)) (caps h 18) (by decide) (degree h 3 [2, 8, 13] 18 [19, 20, 21] rfl) (degree h 4 [3, 9, 14] 18 [22, 23, 24] rfl) q

theorem step17 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk17 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) = true) :
    walk18 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) (d.getD 17 0) = true := by
  unfold walk17 at p
  have q := pass (by
    exact quad h 71 (by decide)
    ) p
  exact last_ok (a := weight d [1, 7, 13, 14, 15, 16]) (c := 3) (x := d.getD 17 0) (f := walk18 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0)) (caps h 17) (finish h 2 [1, 7, 13, 14, 15, 16] 17 rfl) q

theorem step16 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk16 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) = true) :
    walk17 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) (d.getD 16 0) = true := by
  unfold walk16 at p
  have q := pass (by
    exact quad h 39 (by decide)
    ) p
  exact next_ok (a := weight d [1, 7, 13, 14, 15]) (b := weight d [5, 11]) (c := 3) (x := d.getD 16 0) (f := walk17 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0)) (caps h 16) (by decide) (degree h 2 [1, 7, 13, 14, 15] 16 [17] rfl) (degree h 6 [5, 11] 16 [20, 23, 25, 27] rfl) q

theorem step15 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk15 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) = true) :
    walk16 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) (d.getD 15 0) = true := by
  unfold walk15 at p
  have q := pass (by
    exact quad h 23 (by decide)
    ) p
  exact next_ok (a := weight d [1, 7, 13, 14]) (b := weight d [4, 10]) (c := 3) (x := d.getD 15 0) (f := walk16 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0)) (caps h 15) (by decide) (degree h 2 [1, 7, 13, 14] 15 [16, 17] rfl) (degree h 5 [4, 10] 15 [19, 22, 25, 26] rfl) q

theorem step14 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk14 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) = true) :
    walk15 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) (d.getD 14 0) = true := by
  unfold walk14 at p
  have q := pass (by
    exact quad h 15 (by decide)
    ) p
  exact next_ok (a := weight d [1, 7, 13]) (b := weight d [3, 9]) (c := 2) (x := d.getD 14 0) (f := walk15 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0)) (caps h 14) (by decide) (degree h 2 [1, 7, 13] 14 [15, 16, 17] rfl) (degree h 4 [3, 9] 14 [18, 22, 23, 24] rfl) q

theorem step13 {d : List ℕ} (h : validDeficit28 d = true) (l : isLexMinD8 d = true)
    (p : walk13 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) = true) :
    walk14 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) (d.getD 13 0) = true := by
  unfold walk13 at p
  have q := pass (by
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    apply Bool.and_eq_true_iff.mpr; constructor
    exact lex h l true 1 7
    exact lex h l true 7 2
    exact lex h l false 1 13
    exact lex h l false 2 2
    ) p
  exact next_ok (a := weight d [1, 7]) (b := weight d [2, 8]) (c := 1) (x := d.getD 13 0) (f := walk14 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0)) (caps h 13) (by decide) (degree h 2 [1, 7] 13 [14, 15, 16, 17] rfl) (degree h 3 [2, 8] 13 [18, 19, 20, 21] rfl) q

theorem step12 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk12 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) = true) :
    walk13 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) (d.getD 12 0) = true := by
  have q := p
  exact last_ok (a := weight d [0, 7, 8, 9, 10, 11]) (c := 2) (x := d.getD 12 0) (f := walk13 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0)) (caps h 12) (finish h 1 [0, 7, 8, 9, 10, 11] 12 rfl) q

theorem step11 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk11 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) = true) :
    walk12 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) (d.getD 11 0) = true := by
  have q := p
  exact next_ok (a := weight d [0, 7, 8, 9, 10]) (b := weight d [5]) (c := 3) (x := d.getD 11 0) (f := walk12 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0)) (caps h 11) (by decide) (degree h 1 [0, 7, 8, 9, 10] 11 [12] rfl) (degree h 6 [5] 11 [16, 20, 23, 25, 27] rfl) q

theorem step10 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk10 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) = true) :
    walk11 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) (d.getD 10 0) = true := by
  have q := p
  exact next_ok (a := weight d [0, 7, 8, 9]) (b := weight d [4]) (c := 3) (x := d.getD 10 0) (f := walk11 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0)) (caps h 10) (by decide) (degree h 1 [0, 7, 8, 9] 10 [11, 12] rfl) (degree h 5 [4] 10 [15, 19, 22, 25, 26] rfl) q

theorem step9 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk9 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) = true) :
    walk10 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) (d.getD 9 0) = true := by
  have q := p
  exact next_ok (a := weight d [0, 7, 8]) (b := weight d [3]) (c := 3) (x := d.getD 9 0) (f := walk10 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0)) (caps h 9) (by decide) (degree h 1 [0, 7, 8] 9 [10, 11, 12] rfl) (degree h 4 [3] 9 [14, 18, 22, 23, 24] rfl) q

theorem step8 {d : List ℕ} (h : validDeficit28 d = true) (_l : isLexMinD8 d = true)
    (p : walk8 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) = true) :
    walk9 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) (d.getD 8 0) = true := by
  have q := p
  exact next_ok (a := weight d [0, 7]) (b := weight d [2]) (c := 2) (x := d.getD 8 0) (f := walk9 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0)) (caps h 8) (by decide) (degree h 1 [0, 7] 8 [9, 10, 11, 12] rfl) (degree h 3 [2] 8 [13, 18, 19, 20, 21] rfl) q

theorem step7 {d : List ℕ} (h : validDeficit28 d = true) (l : isLexMinD8 d = true)
    (p : walk7 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) = true) :
    walk8 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0) = true := by
  unfold walk7 at p
  have q := pass (by
    apply Bool.and_eq_true_iff.mpr; constructor
    exact lex h l true 7 1
    exact lex h l false 0 7
    ) p
  exact next_ok (a := weight d [0]) (b := weight d [1]) (c := 1) (x := d.getD 7 0) (f := walk8 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0)) (caps h 7) (by decide) (degree h 1 [0] 7 [8, 9, 10, 11, 12] rfl) (degree h 2 [1] 7 [13, 14, 15, 16, 17] rfl) q
end LeapsInBounds.Proofs.OneLow112.Prefix
