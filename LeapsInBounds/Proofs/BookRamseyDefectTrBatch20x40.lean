module
public import LeapsInBounds.Proofs.BookRamseyDefectTrReplay
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x40
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 500000000
set_option Elab.async false
variable {r d : Mat} (s : Layout r 20) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 25770468368)
cohortProof "6BBAACmBpPGDJDGPDGMhBGDJDGPDGMbCBCBDCBJCBDGMCBDGBABCKkVBCBFBLBXBDvPlhFDyPukED7PoED-PoEDkQoEDzQugED8QkhFDoRoEDpSjiFDySukED7SoED-SoEDkToEDzTugED2TiiFDoUoEDjVugEDkVugEDlVugEDmViqFDoViqFDsVkpFDuVkpFD4VoED5VoED6VoED7VoED-VqjEDkWsjEDwWugEDxWugEDyWugEDzWugED2WyjED8W0jEEpPnVikgkIE2QnVikgkIEvSnVxglgoCE8TnVxglgnKEpVnViigkEEvVnVgjggGEpPtVxglgoCE2QtVxglgnKEvStVkkgoIE8TtVkkgoIEpVtVgjggGEvVtVkhgoCHBnVAHABtVHBpPAHB2QAHBvSAHB8TAHBpVAHBvVAHAA"
include s h eq in
theorem close : False := c57 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x40
