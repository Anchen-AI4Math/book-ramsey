module
public import LeapsInBounds.Proofs.BookRamseyDefectTrReplay
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch25x0
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 500000000
set_option Elab.async false
variable {r d : Mat} (s : Layout r 25) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 68294736)
cohortProof "xCBAACkBpPGDJDGPDGMhBGDJDGPDGMbCBCECKCBDGMCBDGBABCKkVBCBFBLBXBBBACKraCBCECyCC-CCACAP1wBMGDDMGDDkBGD3CGDDpPzkEDyPmhFD-PliEDkQzgEDzQwED2QliED8QwEDoRliEDpSzkEDvSliEDySliFD7SliFDkTzgEDzTwED2TwED8TwEDoUwEDjVliFDkVliFDlVliFDsVzgEDtVzgEDuVzgED4VzgED5VzgED6VzgED7VliFD-VqhFDkWzgEDwWwEDxWwEDyWwEDzWwED2WwED8WwEDrazgFDtazgFDualiEDwaliEDodliEDqdliEDogBgKDqgBgKDnxBsiFDqxBshFDtxBvgED5xBzgED_xBxiFDlyBzgEDpzByhFDyzBqhFDp2BxiFDv2BliEDy2BkqFE2anVsglgoCEhxB0akqm4gOE7P0akqmwgCE-SnVikgkIEmV0aihlgwCEoV0aihlgwCE1wBvPlggKEiyBvPyglkhOEvzBvPlggKE2aoVsglgoCHBoVAHABnVHB2aAHB-SAHAB0aHBhxBAHB7PAHBmVAHABvPHB1wBAHBiyBAHBvzBAHAA"
include s h eq in
theorem close : False := c80 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch25x0
