module
public import ArchivedRowTree
public import PackedOuterCoverage

@[expose] public section
open OuterRowCoverage PackedOuterCoverage
namespace MixedRow

def countByte (x : Nat) := (List.range 8).countP x.testBit
def maskWhere (p : Nat → Bool) := (List.range 16).foldl
  (fun out j => if p j then out + 2^j else out) 0

abbrev Spec := Nat × Nat × Nat
def splitCap (mask cap : Nat) : Spec := (mask % 256, mask / 256, cap)
def spec (c : Cut) : Spec := (c.low.mask, c.high, c.cap)
def attachment (v : Nat) := ArchivedRowTree.groups[v]?.getD 0

/-- The first constraint forbids the diagonal and all equal-triple neighbours.
The eight remaining inequalities bound common red neighbours on each mixed spine. -/
def bounds (v : Nat) : List Spec :=
  let a := attachment v
  splitCap (maskWhere (fun j => attachment j == a)) 0 ::
    (List.range 8).map (fun j =>
      let used := (a.testBit ((j+7)%8)).toNat + (a.testBit ((j+1)%8)).toNat
      splitCap (maskWhere (fun w => (attachment w).testBit j))
        ((if a.testBit j then 2 else 4) - used))

def within (hi lo : Nat) (s : Spec) : Prop :=
  countByte (lo &&& s.1) + countByte (hi &&& s.2.1) ≤ s.2.2

def Admissible (v m : Nat) : Prop :=
  m < 65536 ∧ countByte (m/256) + countByte (m%256) = 6 ∧
    ∀ s ∈ bounds v, within (m/256) (m%256) s

end MixedRow
