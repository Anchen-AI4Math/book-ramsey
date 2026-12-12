module
public import LeapsInBounds.Proofs.BookRamseyDefectTrReplay
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x25
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 500000000
set_option Elab.async false
variable {r d : Mat} (s : Layout r 20) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8724555872)
cohortProof "gCBAABmBpPGDJDGPDGMhBGDJDGPDGMbBCBCDBCJBCDGMBCDGBAACmBpPGDJDGPDGMhBGDJDGPDGMbCBCBDCBJCBDGMCBDGBABCKkVBCBFBLBXBDpPjhFDvPkEDyPkED-P-kEDkQkEDzQwED2QwED8QkEDoRwEDpSjgFDvSkEDySkED7SpgFD-S-kEDkTkEDzTwED2TwED8TkEDoUwEDjV-gEDkV-gEDlV-gEDpVjjEDsVkEDtVkEDuVkEDvVkED7VhgBD-V-kEDkWkEDwWwEDxWwEDyWwEDzWwED2WyjED8WkEE7PnVpglgoCEmVnV8gk4hIE4VnVgjggGEoVnV8gk4hIE6VnVgjggGE7P5V2gkshIEmV5VgjggGE4V5V2gkshIEoV5VgjggGE6V5V2gkshIE7PoVpglgoCEmVoV8gk4hIE4VoVgjggGE7P6V2gkshIEmV6VgjggGE4V6V2gkshIHB6VAHBoVC4VBHAC4VBHAB5VHB7PAHBmVAHB4VAHBoVAHAA"
include s h eq in
theorem close : False := c63 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x25
