module

public import RamseyPlatformPageCounters

@[expose] public section

namespace RamseyCNF.PlatformRoot

open RamseyCNF.PlatformPages
open LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamseyCover
open LeapsInBounds.Proofs.BookRamseyPageCaps

theorem compl_comap_equiv {n : Nat} (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n) :
    (G.comap e)ᶜ = Gᶜ.comap e := by
  ext u v
  simp [SimpleGraph.compl_adj, SimpleGraph.comap_adj, e.injective.ne_iff]

theorem pageCaps_relabel {n s t : Nat} (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n)
    (caps : PageCaps s t G) : PageCaps s t (G.comap e) := by
  have red := (avoids_iff_page_cap G).2 caps.1
  have blue := (avoids_iff_page_cap Gᶜ).2 caps.2
  constructor
  · apply (avoids_iff_page_cap _).1
    intro book
    exact red (book.map e.toEmbedding (fun _ _ h => h))
  · apply (avoids_iff_page_cap _).1
    intro book
    rw [compl_comap_equiv] at book
    exact blue (book.map e.toEmbedding (fun _ _ h => h))

/-- In the fixed root, vertices 1 and 2 are isolated inside the neighbour set,
and the cycle is 3,4,…,10,3. Unspecified edges have no fixed value. -/
def rootedColor (u v : Fin 25) : Option Bool :=
  let lo := min u.val v.val
  let hi := max u.val v.val
  if lo = hi then none
  else if lo = 0 then some (decide (hi ≤ 10))
  else if hi ≤ 10 then some (decide (3 ≤ lo ∧ (hi = lo+1 ∨ (lo = 3 ∧ hi = 10))))
  else none

def FixedRoot (G : SimpleGraph (Fin 25)) : Prop :=
  ∀ u v c, rootedColor u v = some c → redBit G u v = c

theorem fixedRoot_relabel (G : SimpleGraph (Fin 25)) (e : Fin 25 ≃ Fin 25)
    (fixed : FixedRoot G) (preserved : ∀ u v, rootedColor (e u) (e v) = rootedColor u v) :
    FixedRoot (G.comap e) := by
  intro u v color h
  change redBit G (e u) (e v) = color
  exact fixed (e u) (e v) color ((preserved u v).trans h)

abbrev FixedUnit := (Fin 25 × Fin 25) × Bool

def rootUnitPairs : List (Fin 25 × Fin 25) :=
  (List.finRange 25).flatMap (fun u => (List.finRange 25).filterMap (fun v =>
    if 0 < u.val ∧ u < v ∧ v.val ≤ 10 then some (u,v) else none)) ++
  ((List.finRange 25).filter (fun v => v != 0)).map (fun v => (0,v))

def rootUnits : List FixedUnit :=
  rootUnitPairs.filterMap (fun p => (rootedColor p.1 p.2).map (fun c => (p,c)))

def unitDimacs (unit : FixedUnit) : Int :=
  let u := unit.1.1.val
  let v := unit.1.2.val
  let number : Int := (u*(49-u)/2 + v-u : Nat)
  if unit.2 then number else -number

theorem root_unit_condition (G : SimpleGraph (Fin 25)) (fixed : FixedRoot G)
    (unit : FixedUnit) (recorded : unit ∈ rootUnits) :
    (ModelBlock.fixed (canonicalEdge unit.1.1 unit.1.2,unit.2)).condition
      (graphAssignment (List.finRange 25) (redBit G)) := by
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp recorded
  cases he : rootedColor p.1 p.2 with
  | none => simp [he] at hp
  | some color =>
    have equal : (p,color) = unit := by simpa [he] using hp
    subst unit
    change (graphAssignment _ _ (canonicalEdge p.1 p.2) == color) = true
    rw [canonicalEdge_eval _ _ (redBit_symm G), fixed p.1 p.2 color he]
    cases color <;> rfl

end RamseyCNF.PlatformRoot
