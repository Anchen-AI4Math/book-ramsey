module
public import LeapsInBounds.Proofs.BookRamseyDefectContactClose
public import LeapsInBounds.Proofs.BookRamseyDefectTrioTable
public import LeapsInBounds.Proofs.BookRamseyDefectDuoRows
public import LeapsInBounds.Proofs.WeightedEdgeCover
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Dual
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096


open WeightedEdgeCover


namespace Trio
open Duo

theorem singletons :
    (∀ w : V, d.M.getD w.val 0 = d.M.getD 8 0 → w = 8) ∧
    (∀ w : V, d.M.getD w.val 0 = d.M.getD 12 0 → w = 12) ∧
    (∀ j : J d, bits d 50725 j = xVec.getD j.val 0) := by decide +kernel

theorem exclude {A : Fin 25 → Fin 25 → ℤ}
    (a : Fin 5 ≃ {u // u ∈ lowVertices A})
    (b : Fin 20 ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot d.model A a b := by
  intro h
  obtain ⟨blue,hx,hy⟩ := Duo.trio h
  have f (j : J d) : actual d b 8 j = xVec.getD j.val 0 := by
    unfold actual
    rw [hx]
    rfl
  have g (j : J d) : actual d b 12 j = yVec.getD j.val 0 := by
    unfold actual
    rw [hy]
    rfl
  obtain ⟨bd,sm⟩ := Duo.bounds h 8 12 (by decide) blue
  simp only [f,g] at bd
  obtain ⟨Y,hY,he⟩ := readable (overlap d b 8 12) bd sm
  obtain ⟨sx,sy,bx⟩ := singletons
  obtain ⟨b',h',ht,hb⟩ := transport h 8 12 50725 Y sx sy
    (fun j => (bx j).trans (f j).symm)
    (fun j => (he j).1.trans (g j).symm) (fun j => (he j).2)
  apply no_normal (all Y hY) h'
  · rw [pivots.1]
    exact ht
  · rw [pivots.2]
    exact hb
#print axioms exclude
end Trio

def fourLeft : List Design := [designs[0],designs[26],designs[27],designs[29]]

theorem cover_110_four {A : Fin 25 → Fin 25 → ℤ}
    (h : Avoiding 2 9 A) (d : ∀ u, deg A u = 8 ∨ deg A u = 9)
    (edges : redEdgeCount A = 110) : ∃ c ∈ fourLeft, Occurs A c := by
  obtain ⟨c,hc,occ⟩ := cover_110_five h d edges
  have sub : c = designs[36] ∨ c ∈ fourLeft := by
    simp only [fiveLeft,fourLeft,List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    tauto
  rcases sub with rfl|hn
  · obtain ⟨a,b,hr,_⟩ := occ
    exact (Trio.exclude a b hr).elim
  · exact ⟨c,hn,occ⟩
#print axioms cover_110_four

end Five.Dual
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
