module
public import LeapsInBounds.Proofs.BookRamseyDefectPairs
public import LeapsInBounds.Proofs.BookRamseyDefectColumn
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta

abbrev I := Fin 5
abbrev V := Fin 20
abbrev Mat := V → V → ℤ
def q : QModel := ⟨5,1,[24,20,10,5,3],[1,1,1,2,2,2,4,4,4,8,8,8,13,14,16,16,16,19,22,25]⟩
def mask (x : V) := q.M.getD x.val 0
def t (i : I) : V := ([19,18,13,12,17] : List V).getD i.val 0
def S (i : I) := Finset.univ.filter fun x : V => mask x = 2^i.val
def T := Finset.univ.filter fun x : V => bitCountN 5 (mask x) = 3
def col (i : I) := Finset.univ.filter fun x : V => (mask x).testBit i.val
def O (i : I) := T \ col i
def far (i j : I) : Bool := !(mask (t i)).testBit j.val
def ct (r : Mat) (x : V) (s : Finset V) := ∑ z ∈ s, r x z
def dot (r : Mat) (x y : V) := ∑ z, r x z * r y z

structure Laws (r d : Mat) : Prop where
  bit : ∀ x y, r x y = 0 ∨ r x y = 1
  sym : ∀ x y, r x y = r y x
  loop : ∀ x, r x x = 0
  nn : ∀ x y, 0 ≤ d x y
  cap : ∀ x y, x ≠ y → dot r x y + 2*r x y + d x y = 4 - (bitCountN 5 (mask x &&& mask y) : ℤ)
  dr : ∀ i, ∀ x ∈ S i, (∑ z, d x z) = 3
  dc : ∀ i, ∀ x ∈ S i, ∀ j, ct d x (col j) = 1
  tr : ∀ i, ∀ x ∈ S i, ct r x T = 2
  mix : ∀ i, ∀ x ∈ S i, ∀ j, ct r x (col j) = (if far i j then 3 else 2)
  tt : ∀ i, ∀ z ∈ T, r (t i) z = 0
  ts : ∀ i j, ct r (t i) (S j) = (if i = j then 0 else if far i j then 2 else 1)
  cross : ∀ i j, (∑ x ∈ S i, ct r x (S j)) = (if i = j ∨ far i j then 4 else 3)

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Penta
