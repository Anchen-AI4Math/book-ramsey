module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x8
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 12) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 2199057999904)
include s h in
private theorem c0 : Cut (present s) 0 413673920061489215433984407247952293763474375614311835534762284040453685928547765653470781373480954170772202915950609881296122151113079152519500311308911710243764653349872678091292078429308677572572121596621930895507456 := twoCut s h 0 0 1 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 424705224587693190031441863662814121354690601832482089731963060772918539701304769272405050879787831470615927410432170078526833029189089728886895101832832562990904861049966524767444801921527399295115126878870064192290816 := twoCut s h 0 0 2 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 (2^722 ||| 2^721 ||| 2^554 ||| 2^553 ||| 2^542 ||| 2^541 ||| 2^536 ||| 2^535 ||| 2^533 ||| 2^532) := twoCut s h 0 1 2 (by decide +kernel)
include s h eq in
private theorem c3 : Cut (present s) (2^441) 0 := oneCut s h eq 441 4452 (by decide +kernel)
include s h eq in
private theorem c4 : Cut (present s) (2^447) 0 := oneCut s h eq 447 132 (by decide +kernel)
include s h eq in
private theorem c5 : Cut (present s) (2^450) 0 := oneCut s h eq 450 132 (by decide +kernel)
include s h eq in
private theorem c6 : Cut (present s) (2^459) 0 := oneCut s h eq 459 4452 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^462) 0 := oneCut s h eq 462 4302 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^468) 0 := oneCut s h eq 468 4188 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^489) 0 := oneCut s h eq 489 4188 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^495) 0 := oneCut s h eq 495 132 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^498) 0 := oneCut s h eq 498 132 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^507) 0 := oneCut s h eq 507 5153 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^510) 0 := oneCut s h eq 510 4302 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^516) 0 := oneCut s h eq 516 132 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^531) 0 := oneCut s h eq 531 4174 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^532) 0 := oneCut s h eq 532 4174 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^533) 0 := oneCut s h eq 533 4174 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^537) 0 := oneCut s h eq 537 5123 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^540) 0 := oneCut s h eq 540 132 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^541) 0 := oneCut s h eq 541 132 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^542) 0 := oneCut s h eq 542 132 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^543) 0 := oneCut s h eq 543 132 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^546) 0 := oneCut s h eq 546 132 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5656 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^553) 0 := oneCut s h eq 553 5656 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^558) 0 := oneCut s h eq 558 4302 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^564) 0 := oneCut s h eq 564 4188 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^627) 0 := oneCut s h eq 627 192 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^630) 0 := oneCut s h eq 630 192 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^636) 0 := oneCut s h eq 636 68 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^648) 0 := oneCut s h eq 648 4188 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^675) 0 := oneCut s h eq 675 96 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^678) 0 := oneCut s h eq 678 96 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^684) 0 := oneCut s h eq 684 68 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^696) 0 := oneCut s h eq 696 96 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^720) 0 := oneCut s h eq 720 96 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^721) 0 := oneCut s h eq 721 96 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^722) 0 := oneCut s h eq 722 96 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^723) 0 := oneCut s h eq 723 96 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^726) 0 := oneCut s h eq 726 96 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^534 ||| 2^535) 0 := pairCut s h eq 535 534 273420364 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^534 ||| 2^536) 0 := pairCut s h eq 536 534 273420364 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^534 ||| 2^554) 0 := pairCut s h eq 554 534 337254403 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^535 ||| 2^555) 0 := pairCut s h eq 535 555 337254409 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^536 ||| 2^555) 0 := pairCut s h eq 536 555 337254409 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^554 ||| 2^555) 0 := pairCut s h eq 554 555 1572888 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^535 ||| 2^536) 0 := pairCut s h eq 536 535 273420364 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^535 ||| 2^554) 0 := pairCut s h eq 554 535 337254403 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^555) 0 := propagate (add 553 (c25 s h eq) (add 721 (c37 s h eq) (add 722 (c38 s h eq) (add 532 (c16 s h eq) (add 533 (c17 s h eq) (add 542 (c21 s h eq) (add 541 (c20 s h eq) (add 535 (c44 s h eq) (add 536 (c45 s h eq) (add 554 (c46 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) 0 (2^554 ||| 2^536) := propagate (add 507 (c12 s h eq) (add 510 (c13 s h eq) (add 627 (c28 s h eq) (add 498 (c11 s h eq) (add 495 (c10 s h eq) (add 489 (c9 s h eq) (add 630 (c29 s h eq) (add 468 (c8 s h eq) (add 636 (c30 s h eq) (add 722 (c38 s h eq) (add 720 (c36 s h eq) (add 462 (c7 s h eq) (add 459 (c6 s h eq) (add 450 (c5 s h eq) (add 447 (c4 s h eq) (add 441 (c3 s h eq) (add 696 (c35 s h eq) (add 564 (c27 s h eq) (add 558 (c26 s h eq) (add 684 (c34 s h eq) (add 723 (c39 s h eq) (add 726 (c40 s h eq) (add 552 (c24 s h eq) (add 678 (c33 s h eq) (add 675 (c32 s h eq) (add 546 (c23 s h eq) (add 543 (c22 s h eq) (add 542 (c21 s h eq) (add 540 (c19 s h eq) (add 537 (c18 s h eq) (add 555 (c49 s h eq) (add 533 (c17 s h eq) (add 531 (c15 s h eq) (add 648 (c31 s h eq) (add 516 (c14 s h eq) (add 541 (c20 s h eq) (add 532 (c16 s h eq) (add 721 (c37 s h eq) (add 553 (c25 s h eq) (add 535 (c2 s h) (add 534 (c1 s h) (add 0 (c41 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^536) 0 := propagate (add 516 (c14 s h eq) (add 648 (c31 s h eq) (add 531 (c15 s h eq) (add 532 (c16 s h eq) (add 555 (c49 s h eq) (add 726 (c40 s h eq) (add 537 (c18 s h eq) (add 540 (c19 s h eq) (add 541 (c20 s h eq) (add 543 (c22 s h eq) (add 546 (c23 s h eq) (add 675 (c32 s h eq) (add 678 (c33 s h eq) (add 552 (c24 s h eq) (add 553 (c25 s h eq) (add 723 (c39 s h eq) (add 684 (c34 s h eq) (add 558 (c26 s h eq) (add 564 (c27 s h eq) (add 696 (c35 s h eq) (add 441 (c3 s h eq) (add 447 (c4 s h eq) (add 450 (c5 s h eq) (add 459 (c6 s h eq) (add 462 (c7 s h eq) (add 720 (c36 s h eq) (add 721 (c37 s h eq) (add 636 (c30 s h eq) (add 468 (c8 s h eq) (add 630 (c29 s h eq) (add 489 (c9 s h eq) (add 495 (c10 s h eq) (add 498 (c11 s h eq) (add 627 (c28 s h eq) (add 510 (c13 s h eq) (add 507 (c12 s h eq) (add 534 (c42 s h eq) (add 535 (c47 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) 0 (2^554) := propagate (add 536 (c51 s h eq) (add 0 (c50 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^534) 0 := propagate (add 554 (c52 s h eq) (add 0 (c43 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^535) 0 := propagate (add 554 (c52 s h eq) (add 0 (c48 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) 0 0 := propagate (add 535 (c54 s h eq) (add 534 (c53 s h eq) (add 507 (c12 s h eq) (add 510 (c13 s h eq) (add 627 (c28 s h eq) (add 498 (c11 s h eq) (add 495 (c10 s h eq) (add 489 (c9 s h eq) (add 630 (c29 s h eq) (add 468 (c8 s h eq) (add 636 (c30 s h eq) (add 721 (c37 s h eq) (add 720 (c36 s h eq) (add 462 (c7 s h eq) (add 459 (c6 s h eq) (add 450 (c5 s h eq) (add 447 (c4 s h eq) (add 441 (c3 s h eq) (add 696 (c35 s h eq) (add 564 (c27 s h eq) (add 558 (c26 s h eq) (add 684 (c34 s h eq) (add 723 (c39 s h eq) (add 553 (c25 s h eq) (add 552 (c24 s h eq) (add 678 (c33 s h eq) (add 675 (c32 s h eq) (add 546 (c23 s h eq) (add 543 (c22 s h eq) (add 541 (c20 s h eq) (add 540 (c19 s h eq) (add 537 (c18 s h eq) (add 726 (c40 s h eq) (add 555 (c49 s h eq) (add 532 (c16 s h eq) (add 531 (c15 s h eq) (add 648 (c31 s h eq) (add 516 (c14 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c55 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x8
