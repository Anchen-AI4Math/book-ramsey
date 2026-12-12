module
public import LeapsInBounds.Proofs.BookRamseyDefectPathSideNormal
public import LeapsInBounds.Proofs.BookRamseyDefectPathSurvivor10
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC100
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC101
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC102
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC103
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC104

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


open Project
variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem Project.actual_fit {t : Choice} {x y : List ℕ} (hr : Reduced a b t)
    (hx : Matches (localRow b l) x) (hy : Matches (localRow b r) y) :
    ∃ f, (∀ i, Represents b i (f i)) ∧ Fit t x y f := by
  choose f hm hf using available hr hx hy
  refine ⟨f,hf,hm,?_,fun s hs k m => cut_actual hr hf s hs k m⟩
  intro i j
  have H := (hf i j).symm.trans ((hr.1.hA.symm _ _).trans (hf j i))
  unfold z at H
  cases hi : (f i).testBit j.val <;> cases hj : (f j).testBit i.val <;> simp [hi,hj] at H ⊢

/-- No realization has the pivot pattern 107015 with the marks at
vertices 13 and 19. There is one canonical X side and five Y sides. -/
theorem exclude10 (hr : Reduced a b twelve[10]) : False := by
  obtain ⟨b',x,y,h',hx,hy,ex,ey⟩ := normal_sides (by decide +kernel) hr
  obtain ⟨f,hg,hf⟩ := Project.actual_fit h' ex ey
  change x ∈ [sideE[0]] at hx
  change y ∈ [sideD[0],sideD[1],sideD[2],sideD[3],sideD[4]] at hy
  rw [List.mem_singleton] at hx
  subst x
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl
  · exact check_sound ok10_0 f hf
  · rw [unique10 f hf] at hg
    exact survivor10 h' hg
  · exact check_sound ok10_2 f hf
  · exact check_sound ok10_3 f hf
  · exact check_sound ok10_4 f hf

#print axioms exclude10
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
