module
public import LeapsInBounds.Proofs.BookRamseyDefectPathExclude10
public import LeapsInBounds.Proofs.BookRamseyDefectPathSurvivor7
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC70
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC71
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC720
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC721
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC73
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC74
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC75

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

private theorem ok7_2 : pass twelve[7] survivor7Rows (allowed twelve[7] sideE[0] sideC[2])
    (.split 4 4352 test7_20 test7_21) = true := by
  rw [pass, Bool.and_eq_true]
  exact ⟨ok7_20,ok7_21⟩

theorem exclude7 (hr : Reduced a b twelve[7]) : False := by
  obtain ⟨b',x,y,h',hx,hy,ex,ey⟩ := normal_sides (by decide +kernel) hr
  obtain ⟨f,hg,hf⟩ := Project.actual_fit h' ex ey
  change x ∈ [sideE[0]] at hx
  change y ∈ [sideC[0],sideC[1],sideC[2],sideC[3],sideC[4],sideC[5]] at hy
  rw [List.mem_singleton] at hx
  subst x
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  have H : ∃ s ∈ survivor7Rows, ∀ i : J, f i = s.getD i.val 0 := by
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pass_sound ok7_0 hf hf.1
    · exact pass_sound ok7_1 hf hf.1
    · exact pass_sound ok7_2 hf hf.1
    · exact pass_sound ok7_3 hf hf.1
    · exact pass_sound ok7_4 hf hf.1
    · exact pass_sound ok7_5 hf hf.1
  obtain ⟨s,hs,hf'⟩ := H
  exact survivor7 h' hs (fun i => by rw [← hf']; exact hg i)

#print axioms exclude7
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
