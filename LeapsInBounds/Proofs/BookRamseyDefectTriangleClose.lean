module
public import LeapsInBounds.Proofs.BookRamseyDefectTrCollect
public import LeapsInBounds.Proofs.BookRamseyDefectTrCanonical
public import LeapsInBounds.Proofs.BookRamseyDefectTrCohort
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem partition_blocks : ∀ k ∈ remaining, ∀ m ∈ Orbit.table k,
    m ∈ Duel.solved k ∨ m ∈ Cohort.remainingBlocks k := by decide +kernel

theorem exclude {A : Fin 25 → Fin 25 → ℤ}
    (a : Fin p.m ≃ {u // u ∈ lowVertices A})
    (b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) :
    ¬ RealizedQuot p A a b := by
  intro hr
  have h := actual hr
  obtain ⟨k,hk,s,m,hm,he⟩ := h.canonical_block
  rcases partition_blocks k hk m hm with hd | hc
  · exact Duel.eliminate s h m hd he
  · exact Cohort.eliminate s h (tinted hr) m hc he

#print axioms partition_blocks
#print axioms exclude
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad
