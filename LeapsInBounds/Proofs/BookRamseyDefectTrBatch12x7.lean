module
public import LeapsInBounds.Proofs.BookRamseyDefectTrReplay
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x7
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 500000000
set_option Elab.async false
variable {r d : Mat} (s : Layout r 12) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 17248163936)
cohortProof "0BBAABmB5NGDJDGVGDJDGPBCBCDBCDGBCDG_BDGMbDGMYBCDBAACmB5NGDJDGVGDJDGPCBCBDCBDGCBDG_BDGMbDGMYCBDBABCK0QBCBFBLBnFBD5NjgFD_NkEDiOkEDrOtmED0OkEDpP0qEDvPkEDyPkED7PtmED-P0qEDkQkEDzQjgFD0QjgFD1QjgFD2QtiED3QtiED4QtiED5QigBD8QkED9QkED-QkED_QkEDiRkEDrRtmEDuRigBD0R8jEDzTwCD2TwCD8TkCDoUwCDjVgGDmVgGDsVkCD4VgGDwWwCDxWwCDyWwCDzWwCD2WwCEuOpRlikqkIEoRpRohgwCEqRpRohgwCEuOqRlikqkIEoRqRohgwCHBqRAHABpRHBuOAHBoRAHAA"
include s h eq in
theorem close : False := c51 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x7
