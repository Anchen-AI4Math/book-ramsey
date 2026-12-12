module
public import LeapsInBounds.Proofs.BookRamseyDefectPathExclude10
public import LeapsInBounds.Proofs.BookRamseyDefectPathSurvivor9
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC900
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC901
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC902
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC903
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC904
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC905
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC910
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC911
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC9120
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC9121
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC913
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC914
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC915
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC920
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC921
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC9220
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC9221
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC9222
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC923
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC924
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC925

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Project

private theorem lock {D : State} {f : J → ℕ} {u : ℕ} (mem : Retains D f) (e : f 4 = u) :
    Retains (put D 4 [u]) f := by
  intro j
  by_cases hj : j = 4
  · subst j; simp [put,e]
  simpa [put,hj] using mem j

private theorem row1 (f : J → ℕ) (hf : Fit twelve[9] sideF[1] sideC[2] f) :
    False := by
  have hu := hf.1 4
  have hm : allowed twelve[9] sideF[1] sideC[2] 4 = [4160,4224,4352,4608,5120,6144] := by decide +kernel
  rw [hm] at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  have he : Retains (allowed twelve[9] sideF[1] sideC[2]) f := hf.1
  rcases hu with h|h|h|h|h|h
  · exact checkAt_sound ok9_12_0 hf (lock he h)
  · exact checkAt_sound ok9_12_1 hf (lock he h)
  · exact checkAt_sound ok9_12_2 hf (lock he h)
  · exact checkAt_sound ok9_12_3 hf (lock he h)
  · exact checkAt_sound ok9_12_4 hf (lock he h)
  · exact checkAt_sound ok9_12_5 hf (lock he h)

private theorem row2 (f : J → ℕ) (hf : Fit twelve[9] sideF[2] sideC[2] f) (h₀ : f 0 ≠ 5634) :
    False := by
  have hu := hf.1 4
  have hm : allowed twelve[9] sideF[2] sideC[2] 4 = [4160,4224,4352,4608,5120,6144] := by decide +kernel
  rw [hm] at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  have he : Retains (put (allowed twelve[9] sideF[2] sideC[2]) 0
      ((allowed twelve[9] sideF[2] sideC[2] 0).filter (· != 5634))) f := by
    intro j
    by_cases hj : j = 0
    · subst j
      simpa [put,h₀] using hf.1 0
    simpa [put,hj] using hf.1 j
  rcases hu with h|h|h|h|h|h
  · exact checkAt_sound ok9_22_0 hf (lock he h)
  · exact checkAt_sound ok9_22_1 hf (lock he h)
  · exact checkAt_sound ok9_22_2 hf (lock he h)
  · exact checkAt_sound ok9_22_3 hf (lock he h)
  · exact checkAt_sound ok9_22_4 hf (lock he h)
  · exact checkAt_sound ok9_22_5 hf (lock he h)

theorem unique9 (f : J → ℕ) (hf : Fit twelve[9] sideF[2] sideC[2] f) :
    f = cand9 := by
  by_contra hn
  let bad := Finset.univ.filter (fun j : J => f j ≠ cand9 j)
  have hne : bad.Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let i := bad.min' hne
  have hi : f i ≠ cand9 i := (Finset.mem_filter.mp (Finset.min'_mem bad hne)).2
  by_cases h₀ : i = 0
  · rw [h₀] at hi
    exact row2 f hf hi
  apply checkAt_sound (ok9_22 i h₀) hf
  intro j
  by_cases hji : j < i
  · have he : f j = cand9 j := by
      by_contra he
      have le : i ≤ j := Finset.min'_le bad j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      exact not_lt_of_ge le hji
    simp [diff9,hji,he]
  by_cases h : i = j
  · subst j
    simpa [diff9,hi] using hf.1 i
  · simpa [diff9,hji,h] using hf.1 j

end Project

open Project
variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem exclude9 (hr : Reduced a b twelve[9]) : False := by
  obtain ⟨b',x,y,h',hx,hy,ex,ey⟩ := normal_sides (by decide +kernel) hr
  obtain ⟨f,hg,hf⟩ := Project.actual_fit h' ex ey
  change x ∈ [sideF[0],sideF[1],sideF[2]] at hx
  change y ∈ [sideC[0],sideC[1],sideC[2],sideC[3],sideC[4],sideC[5]] at hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_sound ok9_00 f hf
  · exact check_sound ok9_01 f hf
  · exact check_sound ok9_02 f hf
  · exact check_sound ok9_03 f hf
  · exact check_sound ok9_04 f hf
  · exact check_sound ok9_05 f hf
  · exact check_sound ok9_10 f hf
  · exact check_sound ok9_11 f hf
  · exact Project.row1 f hf
  · exact check_sound ok9_13 f hf
  · exact check_sound ok9_14 f hf
  · exact check_sound ok9_15 f hf
  · exact check_sound ok9_20 f hf
  · exact check_sound ok9_21 f hf
  · rw [unique9 f hf] at hg
    exact survivor9 h' hg
  · exact check_sound ok9_23 f hf
  · exact check_sound ok9_24 f hf
  · exact check_sound ok9_25 f hf

#print axioms exclude9
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
