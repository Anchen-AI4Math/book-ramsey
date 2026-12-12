module
public import LeapsInBounds.Proofs.BookRamseyDefectTrReplay
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x8
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 500000000
set_option Elab.async false
variable {r d : Mat} (s : Layout r 20) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8590599248)
cohortProof "6BBAACmBpPGDJDGPDGMhBGDJDGPDGMbCBCBDCBJCBDGMCBDGBABCKkVBCBFBLBXBDvP0hFDyPukED7PoED-PoEDkQoEDzQugED8QkhFDoRoEDpSjgFDySukED7SoED-SoEDkToEDzTugED2TjiFDoUoEDjVugEDkVugEDlVugEDmViqFDoViqFDpVjiFDsVkpFDuVkpFD4VoED5VoED6VoED7VoED-VoEDkWoEDwWugEDxWugEDyWugEDzWugED8WxhFEpPnVikgkIE2QnVikgkIEvSnVxglmkKE8TnVxglgoCEvVnVxglgoCE2WnViigkEEpPtVxglgoCE2QtVxglojKEvStVkkgoIE8TtVkkgoIEvVtVkhgoCE2WtVxglgnKHB2WAHBvVAHBnVAHABtVHBpPAHB2QAHBvSAHB8TAHAA"
include s h eq in
theorem close : False := c57 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x8
