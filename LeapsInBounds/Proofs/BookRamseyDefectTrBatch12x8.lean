module
public import LeapsInBounds.Proofs.BookRamseyDefectTrReplay
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x8
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 500000000
set_option Elab.async false
variable {r d : Mat} (s : Layout r 12) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 2199057999904)
cohortProof "4BBAABmB5NGDJDGVGDJDGPBCBCDBCDGBCDG_BDGMbDGMYBCDBAACmB5NGDJDGVGDJDGPCBCBDCBDGCBDG_BDGMbDGMYCBDBABCK0QBCBFBLBnFBD5NkrED_NkEDiOkEDrOkrEDuOumED0O8iEDpP8iEDvPkEDyPkED7PhhFD-PumEDkQkEDzQuiED0QuiED1QuiED5QjgFD8QkED9QkED-QkED_QkEDiRkEDoR4wFDpR4wFDuRumED0R8iEDzTgGD2TgGD8TkCDoU8iEDjVgDDmVgDDsVkCD4VgDDwWgDDxWgDDyWgDDzWgDD2WgDE3Q2Qsik4kIE4Q2Qsik4kIEqR2Qjgm0hKE3QrRpgm0hKE4QrRpgm0hKEqRrR4ggwBE4Q3Qsik4kIEqR3Qjgm0hKHBrRAHAC4QSHB4QAHABqRHB2QAHB3QAHAA"
include s h eq in
theorem close : False := c55 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x8
