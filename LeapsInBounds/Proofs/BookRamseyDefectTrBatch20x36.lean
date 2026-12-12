module
public import LeapsInBounds.Proofs.BookRamseyDefectTrReplay
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x36
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 500000000
set_option Elab.async false
variable {r d : Mat} (s : Layout r 20) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 17247377472)
cohortProof "2BBAABmBpPGDJDGPDGMhBGDJDGPDGMbBCBCDBCJBCDGMBCDGBAACmBpPGDJDGPDGMhBGDJDGPDGMbCBCBDCBJCBDGMCBDGBABCKkVBCBFBLBXBDvPkEDyPuhED-PuhEDkQuhEDzQwED2QwED8QkEDoRwEDpShiFDvSkEDySkED7ShiFD-S-kEDkTkEDzTuhED2TwED8TkEDoUwEDjV-gEDkV-gEDlV-gEDmVipFDoVipFDpVjiFDsVkEDtVkEDuVkEDvVkED4VoxFD5VoxFD-VuhEDkWuhEDwWwEDxWwEDyWwEDzWwED2WyjED8WkEEpPnV8gk4hIE7PnVpgl0iKE7VnVpglgoCE6VnV9gp0iKEpP6Vjgl0iKE7P6V2gkshIE7V6V2gkshIHB7VAHAB6VHBnVAHBpPAHB7PAHAA"
include s h eq in
theorem close : False := c53 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x36
