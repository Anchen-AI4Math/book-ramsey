module
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC0Join
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC2Join
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC3Join
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC4Join
public import LeapsInBounds.Proofs.BookRamseyDefectPathComplete0
public import LeapsInBounds.Proofs.BookRamseyDefectPathComplete1
public import LeapsInBounds.Proofs.BookRamseyDefectPathComplete2
public import LeapsInBounds.Proofs.BookRamseyDefectPathComplete3
public import LeapsInBounds.Proofs.BookRamseyDefectPathComplete4
public import LeapsInBounds.Proofs.BookRamseyDefectPathLP04
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC5Join
public import LeapsInBounds.Proofs.BookRamseyDefectPathExclude68
public import LeapsInBounds.Proofs.BookRamseyDefectPathExclude7
public import LeapsInBounds.Proofs.BookRamseyDefectPathExclude9
public import LeapsInBounds.Proofs.BookRamseyDefectPathExclude10
public import LeapsInBounds.Proofs.BookRamseyDefectPathExclude11

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

open Project

theorem exclude0 (hr : Reduced a b twelve[0]) : False := by
  obtain ⟨a',b',h',z,hz,hf⟩ := tables0 hr
  exact complete0 (fun h m r => byLP0 h m r) h' hz hf

theorem exclude1 (hr : Reduced a b twelve[1]) : False := by
  obtain ⟨a',b',h',z,hz,hf⟩ := tables1 hr
  exact complete1 (fun h m r => byLP1 h m r) h' hz hf

theorem exclude2 (hr : Reduced a b twelve[2]) : False := by
  obtain ⟨a',b',h',z,hz,hf⟩ := tables2 hr
  exact complete2 (fun h m r => byLP2 h m r) h' hz hf

theorem exclude3 (hr : Reduced a b twelve[3]) : False := by
  obtain ⟨a',b',h',z,hz,hf⟩ := tables3 hr
  exact complete3 (fun h m r => byLP3 h m r) h' hz hf

theorem exclude4 (hr : Reduced a b twelve[4]) : False := by
  obtain ⟨a',b',h',z,hz,hf⟩ := tables4 hr
  exact complete4 (fun h m r => byLP4 h m r) h' hz hf

/-- No realization of the 111-edge low path with no triple attachment. -/
theorem exclude (h : RealizedQuot p A a b) : False := by
  obtain ⟨t,ht,a',b',hr⟩ := reduce h
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
  change i < 12 at hi
  interval_cases i
  · exact exclude0 hr
  · exact exclude1 hr
  · exact exclude2 hr
  · exact exclude3 hr
  · exact exclude4 hr
  · exact exclude5 hr
  · exact exclude6 hr
  · exact exclude7 hr
  · exact exclude8 hr
  · exact exclude9 hr
  · exact exclude10 hr
  · exact exclude11 hr

#print axioms exclude

end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair
