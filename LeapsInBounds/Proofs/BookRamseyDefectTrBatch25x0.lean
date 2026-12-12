module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch25x0
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 25) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 68294736)
include s h in
private theorem c0 : Cut (present s) 0 23016818265834196191092925731240384184701894069870594189380339197064618251355878630636238299392430386994318081662959103979524151976359634653501974115733997625080414030414187113441300835515701572406241804301143920091332608 := twoCut s h 0 0 2 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 (2^722 ||| 2^721 ||| 2^698 ||| 2^697 ||| 2^686 ||| 2^685 ||| 2^680 ||| 2^679 ||| 2^677 ||| 2^676) := twoCut s h 0 1 2 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 (2^1034 ||| 2^1032 ||| 2^938 ||| 2^936 ||| 2^854 ||| 2^852 ||| 2^848 ||| 2^846 ||| 2^845 ||| 2^843) := twoCut s h 1 0 2 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 4469699038924546707555010084743533384618821831609536421473844895898389799482255755339814399353944338798607774589888488545856171315006883356756569534143378500400600649460154786476032363892864925502498231911837858054415082676492796513012705973898719835734861266283196691882679932906330341755581755426035008480339879874976500803537752628072223959200571976033637284335358125431775799949322936296715183384910380251093524843419984013530702827282726090086626823474606747317410622822352290280176627424929910897135726778140007608614912 := fullCut s h 2 0 (by decide +kernel)
include s h eq in
private theorem c4 : Cut (present s) (2^489) 0 := oneCut s h eq 489 4243 (by decide +kernel)
include s h eq in
private theorem c5 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5158 (by decide +kernel)
include s h eq in
private theorem c6 : Cut (present s) (2^510) 0 := oneCut s h eq 510 4165 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^516) 0 := oneCut s h eq 516 4115 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^531) 0 := oneCut s h eq 531 144 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^534) 0 := oneCut s h eq 534 4165 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^540) 0 := oneCut s h eq 540 144 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^552) 0 := oneCut s h eq 552 4165 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^585) 0 := oneCut s h eq 585 4243 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^591) 0 := oneCut s h eq 591 4165 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^594) 0 := oneCut s h eq 594 5189 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^603) 0 := oneCut s h eq 603 5189 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^612) 0 := oneCut s h eq 612 4115 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^627) 0 := oneCut s h eq 627 144 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^630) 0 := oneCut s h eq 630 144 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^636) 0 := oneCut s h eq 636 144 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^648) 0 := oneCut s h eq 648 144 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^675) 0 := oneCut s h eq 675 5189 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^676) 0 := oneCut s h eq 676 5189 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^677) 0 := oneCut s h eq 677 5189 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^684) 0 := oneCut s h eq 684 4115 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^685) 0 := oneCut s h eq 685 4115 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^686) 0 := oneCut s h eq 686 4115 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^696) 0 := oneCut s h eq 696 4115 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^697) 0 := oneCut s h eq 697 4115 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^698) 0 := oneCut s h eq 698 4115 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^699) 0 := oneCut s h eq 699 5189 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^702) 0 := oneCut s h eq 702 5162 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4115 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^720) 0 := oneCut s h eq 720 144 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^721) 0 := oneCut s h eq 721 144 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^722) 0 := oneCut s h eq 722 144 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^723) 0 := oneCut s h eq 723 144 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^726) 0 := oneCut s h eq 726 144 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^732) 0 := oneCut s h eq 732 144 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^843) 0 := oneCut s h eq 843 5139 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^845) 0 := oneCut s h eq 845 5139 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^846) 0 := oneCut s h eq 846 4165 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^848) 0 := oneCut s h eq 848 4165 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^936) 0 := oneCut s h eq 936 4165 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^938) 0 := oneCut s h eq 938 4165 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^1032) 0 := oneCut s h eq 1032 320 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^1034) 0 := oneCut s h eq 1034 320 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5196 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5164 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^1581) 0 := oneCut s h eq 1581 4111 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 4115 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^1599) 0 := oneCut s h eq 1599 5201 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 4115 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^1641) 0 := oneCut s h eq 1641 5170 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 5162 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 5201 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 4165 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 5444 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^679 ||| 2^854) 0 := pairCut s h eq 854 679 75502604 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^852 ||| 2^1569) 0 := pairCut s h eq 1569 852 470554948 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^507 ||| 2^852) 0 := pairCut s h eq 507 852 67639620 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^606 ||| 2^679) 0 := pairCut s h eq 606 679 8519810 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^678 ||| 2^852) 0 := pairCut s h eq 678 852 83891234 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^680 ||| 2^852) 0 := pairCut s h eq 680 852 83891234 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^495 ||| 2^1557) 0 := pairCut s h eq 1557 495 327685 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^495 ||| 2^1602) 0 := pairCut s h eq 1602 495 470946834 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^495 ||| 2^1647) 0 := pairCut s h eq 1647 495 327685 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^680 ||| 2^854) 0 := pairCut s h eq 854 680 75502604 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^680) 0 := propagate (add 1034 (c46 s h eq) (add 1032 (c45 s h eq) (add 936 (c43 s h eq) (add 938 (c44 s h eq) (add 843 (c39 s h eq) (add 845 (c40 s h eq) (add 846 (c41 s h eq) (add 848 (c42 s h eq) (add 852 (c63 s h eq) (add 854 (c67 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) 0 (2^679) := propagate (add 680 (c68 s h eq) (add 697 (c28 s h eq) (add 698 (c29 s h eq) (add 686 (c26 s h eq) (add 685 (c25 s h eq) (add 721 (c34 s h eq) (add 722 (c35 s h eq) (add 677 (c23 s h eq) (add 676 (c22 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^854) 0 := propagate (add 679 (c69 s h eq) (add 0 (c58 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^606) 0 := propagate (add 679 (c69 s h eq) (add 0 (c61 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) 0 (2^852) := propagate (add 854 (c70 s h eq) (add 848 (c42 s h eq) (add 846 (c41 s h eq) (add 845 (c40 s h eq) (add 843 (c39 s h eq) (add 938 (c44 s h eq) (add 936 (c43 s h eq) (add 1032 (c45 s h eq) (add 1034 (c46 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^1569) 0 := propagate (add 852 (c72 s h eq) (add 0 (c59 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^507) 0 := propagate (add 852 (c72 s h eq) (add 0 (c60 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^678) 0 := propagate (add 852 (c72 s h eq) (add 0 (c62 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) 0 (2^495) := propagate (add 678 (c75 s h eq) (add 510 (c6 s h eq) (add 630 (c18 s h eq) (add 627 (c17 s h eq) (add 498 (c5 s h eq) (add 636 (c19 s h eq) (add 489 (c4 s h eq) (add 612 (c16 s h eq) (add 606 (c71 s h eq) (add 732 (c38 s h eq) (add 603 (c15 s h eq) (add 726 (c37 s h eq) (add 723 (c36 s h eq) (add 594 (c14 s h eq) (add 722 (c35 s h eq) (add 720 (c33 s h eq) (add 591 (c13 s h eq) (add 585 (c12 s h eq) (add 708 (c32 s h eq) (add 702 (c31 s h eq) (add 699 (c30 s h eq) (add 698 (c29 s h eq) (add 696 (c27 s h eq) (add 686 (c26 s h eq) (add 684 (c24 s h eq) (add 552 (c11 s h eq) (add 507 (c74 s h eq) (add 680 (c68 s h eq) (add 677 (c23 s h eq) (add 675 (c21 s h eq) (add 540 (c10 s h eq) (add 534 (c9 s h eq) (add 531 (c8 s h eq) (add 648 (c20 s h eq) (add 516 (c7 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^1557) 0 := propagate (add 495 (c76 s h eq) (add 0 (c64 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^1602) 0 := propagate (add 495 (c76 s h eq) (add 0 (c65 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^1647) 0 := propagate (add 495 (c76 s h eq) (add 0 (c66 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) 0 0 := propagate (add 1557 (c77 s h eq) (add 1647 (c79 s h eq) (add 1593 (c50 s h eq) (add 1599 (c51 s h eq) (add 1650 (c54 s h eq) (add 1746 (c57 s h eq) (add 1743 (c56 s h eq) (add 1581 (c49 s h eq) (add 1578 (c48 s h eq) (add 1641 (c53 s h eq) (add 1737 (c55 s h eq) (add 1575 (c47 s h eq) (add 1605 (c52 s h eq) (add 1602 (c78 s h eq) (add 1569 (c73 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c80 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch25x0
