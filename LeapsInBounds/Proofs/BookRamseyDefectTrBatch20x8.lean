module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x8
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 20) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8590599248)
include s h in
private theorem c0 : Cut (present s) 0 23016818265834848330439240436665590682547328656134748188875241819861377643633976675203402358561126577494306720062712205124268360472742054741499910263902758512150292364946442456952163851451375206256840103283044390942015488 := twoCut s h 0 0 2 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 (2^722 ||| 2^721 ||| 2^698 ||| 2^697 ||| 2^686 ||| 2^685 ||| 2^680 ||| 2^679 ||| 2^677 ||| 2^676) := twoCut s h 0 1 2 (by decide +kernel)
include s h eq in
private theorem c2 : Cut (present s) (2^495) 0 := oneCut s h eq 495 5172 (by decide +kernel)
include s h eq in
private theorem c3 : Cut (present s) (2^498) 0 := oneCut s h eq 498 4238 (by decide +kernel)
include s h eq in
private theorem c4 : Cut (present s) (2^507) 0 := oneCut s h eq 507 136 (by decide +kernel)
include s h eq in
private theorem c5 : Cut (present s) (2^510) 0 := oneCut s h eq 510 136 (by decide +kernel)
include s h eq in
private theorem c6 : Cut (present s) (2^516) 0 := oneCut s h eq 516 136 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^531) 0 := oneCut s h eq 531 4110 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^540) 0 := oneCut s h eq 540 5156 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^552) 0 := oneCut s h eq 552 136 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^585) 0 := oneCut s h eq 585 5123 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^594) 0 := oneCut s h eq 594 4238 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^603) 0 := oneCut s h eq 603 136 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^606) 0 := oneCut s h eq 606 136 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^612) 0 := oneCut s h eq 612 136 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^627) 0 := oneCut s h eq 627 4110 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^630) 0 := oneCut s h eq 630 5187 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^648) 0 := oneCut s h eq 648 136 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^675) 0 := oneCut s h eq 675 4110 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^676) 0 := oneCut s h eq 676 4110 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^677) 0 := oneCut s h eq 677 4110 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^678) 0 := oneCut s h eq 678 5442 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^680) 0 := oneCut s h eq 680 5442 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^681) 0 := oneCut s h eq 681 5187 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5412 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^686) 0 := oneCut s h eq 686 5412 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^696) 0 := oneCut s h eq 696 136 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^697) 0 := oneCut s h eq 697 136 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^698) 0 := oneCut s h eq 698 136 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^699) 0 := oneCut s h eq 699 136 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^702) 0 := oneCut s h eq 702 136 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^708) 0 := oneCut s h eq 708 136 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^720) 0 := oneCut s h eq 720 4110 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^721) 0 := oneCut s h eq 721 4110 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^722) 0 := oneCut s h eq 722 4110 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^723) 0 := oneCut s h eq 723 4110 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^732) 0 := oneCut s h eq 732 5169 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^489 ||| 2^679) 0 := pairCut s h eq 489 679 8519810 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^534 ||| 2^679) 0 := pairCut s h eq 534 679 8519810 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^591 ||| 2^679) 0 := pairCut s h eq 591 679 339940369 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^636 ||| 2^679) 0 := pairCut s h eq 636 679 75502609 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^679 ||| 2^687) 0 := pairCut s h eq 687 679 75502609 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^679 ||| 2^726) 0 := pairCut s h eq 726 679 4325442 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^489 ||| 2^685) 0 := pairCut s h eq 489 685 75502609 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^534 ||| 2^685) 0 := pairCut s h eq 534 685 338957329 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^591 ||| 2^685) 0 := pairCut s h eq 591 685 8650884 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^636 ||| 2^685) 0 := pairCut s h eq 636 685 8650884 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^685 ||| 2^687) 0 := pairCut s h eq 687 685 2359332 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^685 ||| 2^726) 0 := pairCut s h eq 726 685 342889489 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^726) 0 := propagate (add 676 (c19 s h eq) (add 677 (c20 s h eq) (add 722 (c34 s h eq) (add 680 (c22 s h eq) (add 721 (c33 s h eq) (add 686 (c25 s h eq) (add 698 (c28 s h eq) (add 697 (c27 s h eq) (add 679 (c42 s h eq) (add 685 (c48 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^687) 0 := propagate (add 676 (c19 s h eq) (add 677 (c20 s h eq) (add 722 (c34 s h eq) (add 680 (c22 s h eq) (add 721 (c33 s h eq) (add 686 (c25 s h eq) (add 698 (c28 s h eq) (add 697 (c27 s h eq) (add 679 (c41 s h eq) (add 685 (c47 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^679) 0 := propagate (add 516 (c6 s h eq) (add 648 (c17 s h eq) (add 531 (c7 s h eq) (add 687 (c50 s h eq) (add 540 (c8 s h eq) (add 675 (c18 s h eq) (add 677 (c20 s h eq) (add 678 (c21 s h eq) (add 680 (c22 s h eq) (add 552 (c9 s h eq) (add 681 (c23 s h eq) (add 684 (c24 s h eq) (add 686 (c25 s h eq) (add 726 (c49 s h eq) (add 696 (c26 s h eq) (add 698 (c28 s h eq) (add 699 (c29 s h eq) (add 702 (c30 s h eq) (add 708 (c31 s h eq) (add 585 (c10 s h eq) (add 720 (c32 s h eq) (add 722 (c34 s h eq) (add 594 (c11 s h eq) (add 723 (c35 s h eq) (add 603 (c12 s h eq) (add 732 (c36 s h eq) (add 606 (c13 s h eq) (add 612 (c14 s h eq) (add 630 (c16 s h eq) (add 495 (c2 s h eq) (add 498 (c3 s h eq) (add 627 (c15 s h eq) (add 510 (c5 s h eq) (add 507 (c4 s h eq) (add 489 (c37 s h eq) (add 534 (c38 s h eq) (add 591 (c39 s h eq) (add 636 (c40 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) 0 (2^685) := propagate (add 679 (c51 s h eq) (add 697 (c27 s h eq) (add 698 (c28 s h eq) (add 686 (c25 s h eq) (add 721 (c33 s h eq) (add 680 (c22 s h eq) (add 722 (c34 s h eq) (add 677 (c20 s h eq) (add 676 (c19 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^489) 0 := propagate (add 685 (c52 s h eq) (add 0 (c43 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^534) 0 := propagate (add 685 (c52 s h eq) (add 0 (c44 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^591) 0 := propagate (add 685 (c52 s h eq) (add 0 (c45 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^636) 0 := propagate (add 685 (c52 s h eq) (add 0 (c46 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) 0 0 := propagate (add 636 (c56 s h eq) (add 534 (c54 s h eq) (add 507 (c4 s h eq) (add 510 (c5 s h eq) (add 627 (c15 s h eq) (add 498 (c3 s h eq) (add 495 (c2 s h eq) (add 630 (c16 s h eq) (add 612 (c14 s h eq) (add 606 (c13 s h eq) (add 732 (c36 s h eq) (add 603 (c12 s h eq) (add 489 (c53 s h eq) (add 723 (c35 s h eq) (add 594 (c11 s h eq) (add 722 (c34 s h eq) (add 720 (c32 s h eq) (add 591 (c55 s h eq) (add 585 (c10 s h eq) (add 708 (c31 s h eq) (add 702 (c30 s h eq) (add 699 (c29 s h eq) (add 698 (c28 s h eq) (add 696 (c26 s h eq) (add 726 (c49 s h eq) (add 686 (c25 s h eq) (add 684 (c24 s h eq) (add 681 (c23 s h eq) (add 552 (c9 s h eq) (add 680 (c22 s h eq) (add 678 (c21 s h eq) (add 677 (c20 s h eq) (add 675 (c18 s h eq) (add 540 (c8 s h eq) (add 687 (c50 s h eq) (add 531 (c7 s h eq) (add 648 (c17 s h eq) (add 516 (c6 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c57 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x8
