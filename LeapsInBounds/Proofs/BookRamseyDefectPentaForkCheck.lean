module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaFork
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Fork
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

abbrev v9 : V := ⟨13,by decide⟩
abbrev v13 : V := ⟨18,by decide⟩
abbrev v14 : V := ⟨19,by decide⟩
abbrev v1 : V := ⟨2,by decide⟩
abbrev v7 : V := ⟨11,by decide⟩
abbrev v11 : V := ⟨16,by decide⟩
abbrev v3 : V := ⟨5,by decide⟩
abbrev v12 : V := ⟨17,by decide⟩
abbrev v5 : V := ⟨8,by decide⟩
abbrev v8 : V := ⟨12,by decide⟩
abbrev e : V := ⟨0,by decide⟩
abbrev f : V := ⟨1,by decide⟩
abbrev u : V := ⟨6,by decide⟩
abbrev u' : V := ⟨7,by decide⟩
def lo (i j : V) (a b : R) (d : ℕ) : ℤ :=
  p.pairCap i j d - pairUpper C a b i.val j.val d

def hi (i j : V) (a b : R) (d : ℕ) : ℤ :=
  p.pairCap i j d - pairLower p.n C a b i.val j.val d

def both (i j : V) (l m : ℕ) (a b : R) (n : ℤ) : Bool :=
  a.getD m 0 == b.getD l 0 && decide (n ≤ hi i j a b (a.getD m 0))

def exactD (i j : V) (a b : R) (d : ℕ) (n : ℤ) : Bool :=
  decide (lo i j a b d ≤ n ∧ n ≤ hi i j a b d)


def finalRow (r s a9 a13 a14 a1 a7 a11 a3 a12 a5 a8 : R) (i : V) : Bool :=
  (domain i).any fun t =>
  decide (2 * t.getD 13 0 ≤ a13.getD 4 0) &&
  ([0,1] : List ℕ).any fun d =>
    ([0,1] : List ℕ).any fun g =>
    t.getD 0 0 == d + g &&
    exactD e i r t d 0 && exactD f i s t g 0 &&
    decide (0 ≤ hi i v9 t a9 (t.getD 9 0)) &&
    decide (0 ≤ hi i v13 t a13 (t.getD 13 0)) &&
    decide (0 ≤ hi i v14 t a14 (t.getD 14 0)) &&
    decide (0 ≤ hi i v1 t a1 (t.getD 1 0)) &&
    decide (0 ≤ hi i v7 t a7 (t.getD 7 0)) &&
    decide (0 ≤ hi i v11 t a11 (t.getD 11 0)) &&
    decide (0 ≤ hi i v3 t a3 (t.getD 3 0)) &&
    decide (0 ≤ hi i v12 t a12 (t.getD 12 0)) &&
    decide (0 ≤ hi i v5 t a5 (t.getD 5 0)) &&
    decide (0 ≤ hi i v8 t a8 (t.getD 8 0))

def anyCase : Bool :=
  (domain v9).any fun a9 => (domain v13).any fun a13 =>
  both v9 v13 9 13 a9 a13 0 && (domain v14).any fun a14 =>
  both v9 v14 9 14 a9 a14 0 && both v13 v14 13 14 a13 a14 0 &&
  (domain e).any fun r =>
  exactD e v9 r a9 (r.getD 9 0) 0 &&
  exactD e v13 r a13 (r.getD 13 0) 0 &&
  exactD e v14 r a14 (r.getD 14 0) 0 &&
  (domain f).any fun s =>
  r.getD 0 0 == s.getD 0 0 &&
  a9.getD 0 0 == r.getD 9 0 + s.getD 9 0 &&
  a13.getD 0 0 == r.getD 13 0 + s.getD 13 0 &&
  a14.getD 0 0 == r.getD 14 0 + s.getD 14 0 &&
  exactD e f r s (r.getD 0 0) 1 &&
  exactD f v9 s a9 (s.getD 9 0) 0 &&
  exactD f v13 s a13 (s.getD 13 0) 0 &&
  exactD f v14 s a14 (s.getD 14 0) 0 &&
  (domain v1).any fun a1 =>
  a1.getD 0 0 == r.getD 1 0 + s.getD 1 0 &&
  a1.getD 9 0 == a9.getD 1 0 && a1.getD 13 0 == a13.getD 1 0 && a1.getD 14 0 == a14.getD 1 0 &&
  exactD e v1 r a1 (r.getD 1 0) 0 && exactD f v1 s a1 (s.getD 1 0) 0 &&
  decide (0 ≤ hi v1 v9 a1 a9 (a1.getD 9 0)) &&
  decide (0 ≤ hi v1 v13 a1 a13 (a1.getD 13 0)) &&
  decide (0 ≤ hi v1 v14 a1 a14 (a1.getD 14 0)) &&
  (domain v7).any fun a7 =>
  a7.getD 0 0 == r.getD 7 0 + s.getD 7 0 &&
  a7.getD 9 0 == a9.getD 7 0 && a7.getD 13 0 == a13.getD 7 0 && a7.getD 14 0 == a14.getD 7 0 && a7.getD 1 0 == a1.getD 7 0 &&
  exactD e v7 r a7 (r.getD 7 0) 0 && exactD f v7 s a7 (s.getD 7 0) 0 &&
  decide (0 ≤ hi v7 v9 a7 a9 (a7.getD 9 0)) &&
  decide (0 ≤ hi v7 v13 a7 a13 (a7.getD 13 0)) &&
  decide (0 ≤ hi v7 v14 a7 a14 (a7.getD 14 0)) &&
  decide (0 ≤ hi v7 v1 a7 a1 (a7.getD 1 0)) &&
  (domain v11).any fun a11 =>
  a11.getD 0 0 == r.getD 11 0 + s.getD 11 0 &&
  a11.getD 9 0 == a9.getD 11 0 && a11.getD 13 0 == a13.getD 11 0 && a11.getD 14 0 == a14.getD 11 0 && a11.getD 1 0 == a1.getD 11 0 && a11.getD 7 0 == a7.getD 11 0 &&
  exactD e v11 r a11 (r.getD 11 0) 0 && exactD f v11 s a11 (s.getD 11 0) 0 &&
  decide (0 ≤ hi v11 v9 a11 a9 (a11.getD 9 0)) &&
  decide (0 ≤ hi v11 v13 a11 a13 (a11.getD 13 0)) &&
  decide (0 ≤ hi v11 v14 a11 a14 (a11.getD 14 0)) &&
  decide (0 ≤ hi v11 v1 a11 a1 (a11.getD 1 0)) &&
  decide (0 ≤ hi v11 v7 a11 a7 (a11.getD 7 0)) &&
  (domain v3).any fun a3 =>
  a3.getD 0 0 == r.getD 3 0 + s.getD 3 0 &&
  a3.getD 9 0 == a9.getD 3 0 && a3.getD 13 0 == a13.getD 3 0 && a3.getD 14 0 == a14.getD 3 0 && a3.getD 1 0 == a1.getD 3 0 && a3.getD 7 0 == a7.getD 3 0 && a3.getD 11 0 == a11.getD 3 0 &&
  exactD e v3 r a3 (r.getD 3 0) 0 && exactD f v3 s a3 (s.getD 3 0) 0 &&
  decide (0 ≤ hi v3 v9 a3 a9 (a3.getD 9 0)) &&
  decide (0 ≤ hi v3 v13 a3 a13 (a3.getD 13 0)) &&
  decide (0 ≤ hi v3 v14 a3 a14 (a3.getD 14 0)) &&
  decide (0 ≤ hi v3 v1 a3 a1 (a3.getD 1 0)) &&
  decide (0 ≤ hi v3 v7 a3 a7 (a3.getD 7 0)) &&
  decide (0 ≤ hi v3 v11 a3 a11 (a3.getD 11 0)) &&
  (domain v12).any fun a12 =>
  a12.getD 0 0 == r.getD 12 0 + s.getD 12 0 &&
  a12.getD 9 0 == a9.getD 12 0 && a12.getD 13 0 == a13.getD 12 0 && a12.getD 14 0 == a14.getD 12 0 && a12.getD 1 0 == a1.getD 12 0 && a12.getD 7 0 == a7.getD 12 0 && a12.getD 11 0 == a11.getD 12 0 && a12.getD 3 0 == a3.getD 12 0 &&
  exactD e v12 r a12 (r.getD 12 0) 0 && exactD f v12 s a12 (s.getD 12 0) 0 &&
  decide (0 ≤ hi v12 v9 a12 a9 (a12.getD 9 0)) &&
  decide (0 ≤ hi v12 v13 a12 a13 (a12.getD 13 0)) &&
  decide (0 ≤ hi v12 v14 a12 a14 (a12.getD 14 0)) &&
  decide (0 ≤ hi v12 v1 a12 a1 (a12.getD 1 0)) &&
  decide (0 ≤ hi v12 v7 a12 a7 (a12.getD 7 0)) &&
  decide (0 ≤ hi v12 v11 a12 a11 (a12.getD 11 0)) &&
  decide (0 ≤ hi v12 v3 a12 a3 (a12.getD 3 0)) &&
  (domain v5).any fun a5 =>
  a5.getD 0 0 == r.getD 5 0 + s.getD 5 0 &&
  a5.getD 9 0 == a9.getD 5 0 && a5.getD 13 0 == a13.getD 5 0 && a5.getD 14 0 == a14.getD 5 0 && a5.getD 1 0 == a1.getD 5 0 && a5.getD 7 0 == a7.getD 5 0 && a5.getD 11 0 == a11.getD 5 0 && a5.getD 3 0 == a3.getD 5 0 && a5.getD 12 0 == a12.getD 5 0 &&
  exactD e v5 r a5 (r.getD 5 0) 0 && exactD f v5 s a5 (s.getD 5 0) 0 &&
  decide (0 ≤ hi v5 v9 a5 a9 (a5.getD 9 0)) &&
  decide (0 ≤ hi v5 v13 a5 a13 (a5.getD 13 0)) &&
  decide (0 ≤ hi v5 v14 a5 a14 (a5.getD 14 0)) &&
  decide (0 ≤ hi v5 v1 a5 a1 (a5.getD 1 0)) &&
  decide (0 ≤ hi v5 v7 a5 a7 (a5.getD 7 0)) &&
  decide (0 ≤ hi v5 v11 a5 a11 (a5.getD 11 0)) &&
  decide (0 ≤ hi v5 v3 a5 a3 (a5.getD 3 0)) &&
  decide (0 ≤ hi v5 v12 a5 a12 (a5.getD 12 0)) &&
  (domain v8).any fun a8 =>
  a8.getD 0 0 == r.getD 8 0 + s.getD 8 0 &&
  a8.getD 9 0 == a9.getD 8 0 && a8.getD 13 0 == a13.getD 8 0 && a8.getD 14 0 == a14.getD 8 0 && a8.getD 1 0 == a1.getD 8 0 && a8.getD 7 0 == a7.getD 8 0 && a8.getD 11 0 == a11.getD 8 0 && a8.getD 3 0 == a3.getD 8 0 && a8.getD 12 0 == a12.getD 8 0 && a8.getD 5 0 == a5.getD 8 0 &&
  exactD e v8 r a8 (r.getD 8 0) 0 && exactD f v8 s a8 (s.getD 8 0) 0 &&
  decide (0 ≤ hi v8 v9 a8 a9 (a8.getD 9 0)) &&
  decide (0 ≤ hi v8 v13 a8 a13 (a8.getD 13 0)) &&
  decide (0 ≤ hi v8 v14 a8 a14 (a8.getD 14 0)) &&
  decide (0 ≤ hi v8 v1 a8 a1 (a8.getD 1 0)) &&
  decide (0 ≤ hi v8 v7 a8 a7 (a8.getD 7 0)) &&
  decide (0 ≤ hi v8 v11 a8 a11 (a8.getD 11 0)) &&
  decide (0 ≤ hi v8 v3 a8 a3 (a8.getD 3 0)) &&
  decide (0 ≤ hi v8 v12 a8 a12 (a8.getD 12 0)) &&
  decide (0 ≤ hi v8 v5 a8 a5 (a8.getD 5 0)) &&
  (finalRow r s a9 a13 a14 a1 a7 a11 a3 a12 a5 a8 u || finalRow r s a9 a13 a14 a1 a7 a11 a3 a12 a5 a8 u')

set_option maxHeartbeats 1000000000 in
theorem checked : anyCase = false := by decide +kernel

end Five.Fork
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
