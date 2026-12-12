module
public import LeapsInBounds.Proofs.BookRamseyDefectTrReplay
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x4
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 500000000
set_option Elab.async false
variable {r d : Mat} (s : Layout r 17) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 202123332)
cohortProof "0BBAABoB1MMJPJMbBFDBCGDBCDGJDBCDGGGbJMYtBDBCDMGSG_oBBAACoB1MMJPJMbCEDCBGDCBDGJDCBDGGGbJMYtBDCBDMGSG_oBBABCKqPBIBLBXBvEBD1MhEDhNhEDqNkED5NhEDiOkEDuO4mFDpPhEDqPhEDrPhEDvPhEDyPkEDzPkED0PkED1PhED7PhED-PojFD_PojFDgQojFDhQhEDkQkEDqQkEDzQhED5QhED8QkEDiRkEDoR4hFDuR4hFDpShEDySkED-SoCD2TgGDjVhEDmVgGDnVgGDoVgGDpVhEDsVkED4VoCD-VoCDwWgGD2WgGD1_BhEE3Q2QpikykIE4Q2QpikykIE4Q3QpikykIHB4QAHAB3QHAB2QHAA"
include s h eq in
theorem close : False := c51 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x4
