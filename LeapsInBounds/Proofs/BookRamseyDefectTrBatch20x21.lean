module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x21
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 20) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8658233440)
include s h in
private theorem c0 : Cut (present s) 0 (2^722 ||| 2^721 ||| 2^698 ||| 2^697 ||| 2^686 ||| 2^685 ||| 2^680 ||| 2^679 ||| 2^677 ||| 2^676) := twoCut s h 0 1 2 (by decide +kernel)
include s h eq in
private theorem c1 : Cut (present s) (2^676) 0 := oneCut s h eq 676 1025 (by decide +kernel)
include s h eq in
private theorem c2 : Cut (present s) (2^677) 0 := oneCut s h eq 677 1025 (by decide +kernel)
include s h eq in
private theorem c3 : Cut (present s) (2^679) 0 := oneCut s h eq 679 5139 (by decide +kernel)
include s h eq in
private theorem c4 : Cut (present s) (2^680) 0 := oneCut s h eq 680 5139 (by decide +kernel)
include s h eq in
private theorem c5 : Cut (present s) (2^685) 0 := oneCut s h eq 685 5133 (by decide +kernel)
include s h eq in
private theorem c6 : Cut (present s) (2^686) 0 := oneCut s h eq 686 5133 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^697) 0 := oneCut s h eq 697 5133 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^698) 0 := oneCut s h eq 698 5133 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^721) 0 := oneCut s h eq 721 5139 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^722) 0 := oneCut s h eq 722 5139 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) 0 (2^722) := propagate (add 721 (c9 s h eq) (add 697 (c7 s h eq) (add 698 (c8 s h eq) (add 686 (c6 s h eq) (add 685 (c5 s h eq) (add 680 (c4 s h eq) (add 679 (c3 s h eq) (add 677 (c2 s h eq) (add 676 (c1 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) 0 0 := propagate (add 722 (c11 s h eq) (add 0 (c10 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
theorem close : False := c12 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x21
