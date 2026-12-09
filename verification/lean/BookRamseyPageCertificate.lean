module

public import BookRamseyCertificate
public import RamseyCNFBridge

public section

open Std.Sat
open Std.Tactic.BVDecide
open RamseyCNF

namespace LeapsInBounds.BookRamsey.Certificate

private theorem sat_join {a : Nat → Bool} {f g : CNF Nat}
    (hf : f.Sat a) (hg : g.Sat a) : (f ++ g).Sat a := by
  unfold CNF.Sat at *
  rw [CNF.eval_append, hf, hg]
  rfl

/-- Connect the triangle and counter encoders to a refutation of this precise
    ordered concatenation. All parts use one assignment, including the rest
    of the archived clauses. Variable IDs may be chosen by the caller. -/
theorem excludes_triangle_counter {P : Prop} (x y z red blue : Nat)
    (bit : Nat → Nat → Nat) (xs : List (Literal Nat)) (cap : Nat)
    (rest : CNF Nat) (proof : Array LRAT.IntAction)
    (encode : P → ∃ a : Nat → Bool,
      a red = triangleValue a true x y z ∧ a blue = triangleValue a false x y z ∧
      trueCount a xs ≤ cap ∧
      (∀ j t, j < xs.length → 1 ≤ t → t ≤ j → t ≤ cap →
        a (bit j t) = countBit a (xs.take j) t) ∧ rest.Sat a)
    (checked : LRAT.check proof
      (((triangleBlock true x y z red ++ triangleBlock false x y z blue) ++
        (⟨(counterClauses bit xs cap).toArray⟩ : CNF Nat)) ++ rest) = true) : ¬ P := by
  apply excludes_of_lrat _ checked
  intro h
  obtain ⟨a, hr, hb, hcap, hbit, hrest⟩ := encode h
  exact ⟨a, sat_join (sat_join (redBlueTriangle_sat a x y z red blue hr hb)
    (counterClauses_sat a bit xs cap hcap hbit)) hrest⟩

end LeapsInBounds.BookRamsey.Certificate
