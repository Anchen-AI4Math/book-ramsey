module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x5
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 17) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 202385460)
include s h in
private theorem c0 : Cut (present s) 0 (2^680 ||| 2^679 ||| 2^536 ||| 2^535 ||| 2^512 ||| 2^511 ||| 2^500 ||| 2^499 ||| 2^491 ||| 2^490) := twoCut s h 0 1 2 (by decide +kernel)
include s h eq in
private theorem c1 : Cut (present s) (2^490) 0 := oneCut s h eq 490 129 (by decide +kernel)
include s h eq in
private theorem c2 : Cut (present s) (2^491) 0 := oneCut s h eq 491 129 (by decide +kernel)
include s h eq in
private theorem c3 : Cut (present s) (2^499) 0 := oneCut s h eq 499 132 (by decide +kernel)
include s h eq in
private theorem c4 : Cut (present s) (2^500) 0 := oneCut s h eq 500 132 (by decide +kernel)
include s h eq in
private theorem c5 : Cut (present s) (2^511) 0 := oneCut s h eq 511 5224 (by decide +kernel)
include s h eq in
private theorem c6 : Cut (present s) (2^512) 0 := oneCut s h eq 512 5224 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^535) 0 := oneCut s h eq 535 5265 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^536) 0 := oneCut s h eq 536 5265 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^679) 0 := oneCut s h eq 679 192 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^680) 0 := oneCut s h eq 680 192 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) 0 (2^680) := propagate (add 679 (c9 s h eq) (add 511 (c5 s h eq) (add 500 (c4 s h eq) (add 499 (c3 s h eq) (add 491 (c2 s h eq) (add 490 (c1 s h eq) (add 535 (c7 s h eq) (add 536 (c8 s h eq) (add 512 (c6 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) 0 0 := propagate (add 680 (c11 s h eq) (add 0 (c10 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
theorem close : False := c12 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x5
