module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x9
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 12) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 2199057999906)
include s h in
private theorem c0 : Cut (present s) 0 413673920061489215433984407247952293763474375614311835534762284040453685928547765653470781373480954170772202915950609881296122151113079152519500311308911710243764653349872678091292078429308677572572121596621930895507456 := twoCut s h 0 0 1 (by decide +kernel)
include s h eq in
private theorem c1 : Cut (present s) (2^441) 0 := oneCut s h eq 441 130 (by decide +kernel)
include s h eq in
private theorem c2 : Cut (present s) (2^447) 0 := oneCut s h eq 447 132 (by decide +kernel)
include s h eq in
private theorem c3 : Cut (present s) (2^450) 0 := oneCut s h eq 450 130 (by decide +kernel)
include s h eq in
private theorem c4 : Cut (present s) (2^459) 0 := oneCut s h eq 459 4452 (by decide +kernel)
include s h eq in
private theorem c5 : Cut (present s) (2^462) 0 := oneCut s h eq 462 130 (by decide +kernel)
include s h eq in
private theorem c6 : Cut (present s) (2^468) 0 := oneCut s h eq 468 4188 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^489) 0 := oneCut s h eq 489 4188 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^495) 0 := oneCut s h eq 495 132 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^498) 0 := oneCut s h eq 498 130 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^507) 0 := oneCut s h eq 507 5251 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^510) 0 := oneCut s h eq 510 130 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^516) 0 := oneCut s h eq 516 132 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^531) 0 := oneCut s h eq 531 5123 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^532) 0 := oneCut s h eq 532 5123 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^534) 0 := oneCut s h eq 534 130 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^535) 0 := oneCut s h eq 535 130 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^537) 0 := oneCut s h eq 537 4195 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^540) 0 := oneCut s h eq 540 132 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^541) 0 := oneCut s h eq 541 132 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^543) 0 := oneCut s h eq 543 132 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^546) 0 := oneCut s h eq 546 130 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5656 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^553) 0 := oneCut s h eq 553 5656 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^555) 0 := oneCut s h eq 555 5251 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^558) 0 := oneCut s h eq 558 130 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^564) 0 := oneCut s h eq 564 4188 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^627) 0 := oneCut s h eq 627 192 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^630) 0 := oneCut s h eq 630 130 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^636) 0 := oneCut s h eq 636 68 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^648) 0 := oneCut s h eq 648 4188 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^675) 0 := oneCut s h eq 675 96 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^678) 0 := oneCut s h eq 678 96 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^684) 0 := oneCut s h eq 684 68 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^696) 0 := oneCut s h eq 696 96 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^720) 0 := oneCut s h eq 720 96 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^721) 0 := oneCut s h eq 721 96 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^723) 0 := oneCut s h eq 723 96 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^726) 0 := oneCut s h eq 726 96 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) 0 (2^726) := propagate (add 723 (c37 s h eq) (add 507 (c10 s h eq) (add 510 (c11 s h eq) (add 627 (c27 s h eq) (add 498 (c9 s h eq) (add 495 (c8 s h eq) (add 489 (c7 s h eq) (add 630 (c28 s h eq) (add 468 (c6 s h eq) (add 636 (c29 s h eq) (add 721 (c36 s h eq) (add 720 (c35 s h eq) (add 462 (c5 s h eq) (add 459 (c4 s h eq) (add 450 (c3 s h eq) (add 447 (c2 s h eq) (add 441 (c1 s h eq) (add 696 (c34 s h eq) (add 564 (c26 s h eq) (add 558 (c25 s h eq) (add 684 (c33 s h eq) (add 555 (c24 s h eq) (add 553 (c23 s h eq) (add 552 (c22 s h eq) (add 678 (c32 s h eq) (add 675 (c31 s h eq) (add 546 (c21 s h eq) (add 543 (c20 s h eq) (add 541 (c19 s h eq) (add 540 (c18 s h eq) (add 537 (c17 s h eq) (add 535 (c16 s h eq) (add 534 (c15 s h eq) (add 532 (c14 s h eq) (add 531 (c13 s h eq) (add 648 (c30 s h eq) (add 516 (c12 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) 0 0 := propagate (add 726 (c39 s h eq) (add 0 (c38 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
theorem close : False := c40 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x9
