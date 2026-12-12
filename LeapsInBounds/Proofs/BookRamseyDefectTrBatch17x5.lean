module
public import LeapsInBounds.Proofs.BookRamseyDefectTrReplay
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x5
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 500000000
set_option Elab.async false
variable {r d : Mat} (s : Layout r 17) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 202385460)
cohortProof "NBABCKqPBIBLBXBvEBDqPhEDrPhEDzPkED0PkED_PojFDgQojFD3QxkFD4QxkFDnVgGDoVgGHABoVHAA"
include s h eq in
theorem close : False := c12 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x5
