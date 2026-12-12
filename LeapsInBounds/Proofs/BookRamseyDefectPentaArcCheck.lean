module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaArc
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Arc
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

abbrev x : V := ⟨12,by decide⟩
abbrev y : V := ⟨13,by decide⟩
abbrev z : V := ⟨18,by decide⟩
abbrev e : V := ⟨0,by decide⟩
abbrev f : V := ⟨1,by decide⟩
abbrev w : V := ⟨5,by decide⟩


def lo (i j : V) (a b : R) (d : ℕ) : ℤ :=
  p.pairCap i j d - pairUpper C a b i.val j.val d

def hi (i j : V) (a b : R) (d : ℕ) : ℤ :=
  p.pairCap i j d - pairLower p.n C a b i.val j.val d

def both (i j : V) (l m : ℕ) (a b : R) (n : ℤ) : Bool :=
  a.getD m 0 == b.getD l 0 && decide (n ≤ hi i j a b (a.getD m 0))

def exactD (i j : V) (a b : R) (d : ℕ) (n : ℤ) : Bool :=
  decide (lo i j a b d ≤ n ∧ n ≤ hi i j a b d)

def emptyOK (i : V) (a b c r : R) : Bool :=
  exactD i x r a (r.getD 7 0) 0 && exactD i y r b (r.getD 8 0) 0 &&
    exactD i z r c (r.getD 12 0) 0

def totals (a b c r s : R) : Bool :=
  a.getD 0 0 == r.getD 7 0 + s.getD 7 0 &&
  b.getD 0 0 == r.getD 8 0 + s.getD 8 0 &&
  c.getD 0 0 == r.getD 12 0 + s.getD 12 0 &&
  r.getD 0 0 == s.getD 0 0 && exactD e f r s (r.getD 0 0) 1

def lastOK (a b c r s h : R) : Bool :=
  h.getD 0 0 == r.getD 3 0 + s.getD 3 0 &&
  both w x 3 7 h a 0 && both w y 3 8 h b 0 && both w z 3 12 h c 0 &&
  exactD e w r h (r.getD 3 0) 0 && exactD f w s h (s.getD 3 0) 0

def anyCase : Bool :=
  (domain x).any fun a => (domain y).any fun b =>
  both x y 7 8 a b 1 && (domain z).any fun c =>
  both x z 7 12 a c 1 && both y z 8 12 b c 1 &&
  (domain e).any fun r => emptyOK e a b c r &&
  (domain f).any fun s => totals a b c r s && emptyOK f a b c s &&
  (domain w).any (lastOK a b c r s)

set_option maxHeartbeats 100000000 in
theorem checked : anyCase = false := by decide +kernel

end Five.Arc
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
