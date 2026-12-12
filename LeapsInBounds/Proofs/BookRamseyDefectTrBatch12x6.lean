module
public import LeapsInBounds.Proofs.BookRamseyDefectTrReplay
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x6
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 500000000
set_option Elab.async false
variable {r d : Mat} (s : Layout r 12) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 17248160864)
cohortProof "0BBAABmB5NGDJDGVGDJDGPBCBCDBCDGBCDG_BDGMbDGMYBCDBAACmB5NGDJDGVGDJDGPCBCBDCBDGCBDG_BDGMbDGMYCBDBABCK0QBCBFBLBnFBD5NjkFD_NkEDiOkEDrOoEDuOoED0OkEDpP0qEDvPkEDyPkED7PoED-PoEDkQkED3QqkFD4QqkFD5QjkFD8QkED9QkED-QkED_QkEDiRkEDoRoEDpRoEDqRoEDrRoEDuRoED0R8jEDzTwCD2TwCD8TkCDoUwCDjVgGDmVgGDsVkCD4VoEDwWwCDxWwCDyWwCDzWwCD2WwCEzQ0Qugk8gIE2Q0QqglgoEE1Q0Qugk8gIEzQ1Qugk8gIE2Q1QqglgoEHB2QAHAB1QHB0QAHBzQAHAA"
include s h eq in
theorem close : False := c51 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x6
