module
public import LeapsInBounds.Proofs.BookRamseyDefectTrReplay
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x7
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 500000000
set_option Elab.async false
variable {r d : Mat} (s : Layout r 17) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8658233440)
cohortProof "2BBAABoB1MMJPJMbBFDBCGDBCDGJDBCDGGGbJMYtBDBCDMGSG_oBBAACoB1MMJPJMbCEDCBGDCBDGJDCBDGGGbJMYtBDCBDMGSG_oBBABCKqPBIBLBXBvEBD1MkEDhNtmEDqNkED5NzgFDiOkEDvPkEDyPkEDzPkED0PkED1PkED7PtmED-P4hFD_P4hFDgQ4hFDhQtmEDkQkEDqQkEDzQmqED2QtiED3QtiED4QtiED5QwgBD8QkEDiRkEDoRmqEDuR4xEDpSgGDySkCD-SgGD2TgGDjVgGDmVgGDnVgGDoVgGDpVgGDsVkCD4VgGD-VgGDwWgGD2WyjED1_BkEEuOqP4glgoCEpPqPsik4kIErPqPsik4kIEuOrP4glgoCEpPrPsik4kIHBrPAHABqPHBuOAHBpPAHAA"
include s h eq in
theorem close : False := c53 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x7
