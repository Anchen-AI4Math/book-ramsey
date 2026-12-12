module
public import LeapsInBounds.Proofs.BookRamseyDefectTrReplay
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch25x1
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 500000000
set_option Elab.async false
variable {r d : Mat} (s : Layout r 25) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8724288080)
cohortProof "YBABCKkVBCBFBLBXBBBACKraCBCECyCC-CCDkVugEDlVugEDnVmhFDoVmhFDtVkEDuVkED5VoyFDxWugEDyWugEDramhEDtamhEDuaiIDwaiID0augFD2augFDodwxFDogBmhEDqgBmhEEqd6VngkugIHAB6VHABqdHAA"
include s h eq in
theorem close : False := c23 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch25x1
