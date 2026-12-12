module
public import LeapsInBounds.Proofs.BookRamseyDefectTrReplay
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x9
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 500000000
set_option Elab.async false
variable {r d : Mat} (s : Layout r 12) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 2199057999906)
cohortProof "pBBAABmB5NGDJDGVGDJDGPBCBCDBCDGBCDG_BDGMbDGMYBCDD5NiED_NkEDiOiEDrOkrEDuOiED0O8iEDpP8iEDvPkEDyPiED7PjkFD-PiEDkQkEDzQjgFD0QjgFD2QiED3QiED5QjjED8QkED9QkED_QkEDiRiEDoR4wFDpR4wFDrRjkFDuRiED0R8iEDzTgGD2TiED8TkCDoU8iEDjVgDDmVgDDsVkCD4VgDDwWgDDxWgDDzWgDD2WgDHAB2WHAA"
include s h eq in
theorem close : False := c40 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x9
