module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x30
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 20) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8724817984)
include s h in
private theorem c0 : Cut (present s) 0 23005786960650964019783125733419387530472312010451812299519990805133048765967416973689715476741640876336587670503836967109260994598205730137007516282434915868088924167098865410345333148364201284887204935587913659536375808 := twoCut s h 0 0 1 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 23016818265834848330439240436665590682547328656134748188875241819861377643633976675203402358561126577494306720062712205124268360472742054741499910263902758512150292364946442456952163851451375206256840103283044390942015488 := twoCut s h 0 0 2 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 (2^722 ||| 2^721 ||| 2^698 ||| 2^697 ||| 2^686 ||| 2^685 ||| 2^680 ||| 2^679 ||| 2^677 ||| 2^676) := twoCut s h 0 1 2 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 1656754080867100673237967622642959458362743591191239332887599577495828924893710911148129646356976339430835834478742635901745988672642659591525572128003661111084146565308122717955917858626907686201435329244093123006834967102359065958518281687786335423705343147964762041392944897648484275573635832819494333691461632 := fullCut s h 1 2 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 72398279406913021713707321060681218392803282320363779264292413177804329142932875735908977651175440599918988779114064018710060277435452064994980645893283351560622893628930129798135153614057530814931696600017510987488065779389968471995769705415672449150525653998663065165312430074118620232843022931269890795624613541129613124715188577092114555366168815085056293302468266018788812227479667836517328882661536844080683148689117144476574862050432353031311450238286227800341984937514142615632773481655134787193359782190478932169457664 := fullCut s h 2 1 (by decide +kernel)
include s h eq in
private theorem c5 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5158 (by decide +kernel)
include s h eq in
private theorem c6 : Cut (present s) (2^516) 0 := oneCut s h eq 516 1028 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^534) 0 := oneCut s h eq 534 1040 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^540) 0 := oneCut s h eq 540 5156 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5172 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^585) 0 := oneCut s h eq 585 5123 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^591) 0 := oneCut s h eq 591 5129 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^594) 0 := oneCut s h eq 594 9295 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^603) 0 := oneCut s h eq 603 5129 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^606) 0 := oneCut s h eq 606 5131 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^612) 0 := oneCut s h eq 612 1032 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^627) 0 := oneCut s h eq 627 5123 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^630) 0 := oneCut s h eq 630 1026 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^648) 0 := oneCut s h eq 648 9307 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^681) 0 := oneCut s h eq 681 5123 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5164 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^685) 0 := oneCut s h eq 685 5164 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^686) 0 := oneCut s h eq 686 5164 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^687) 0 := oneCut s h eq 687 5133 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^699) 0 := oneCut s h eq 699 5129 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^702) 0 := oneCut s h eq 702 5194 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4204 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^720) 0 := oneCut s h eq 720 5170 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^721) 0 := oneCut s h eq 721 5170 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^722) 0 := oneCut s h eq 722 5170 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^723) 0 := oneCut s h eq 723 5139 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^726) 0 := oneCut s h eq 726 4210 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^732) 0 := oneCut s h eq 732 5164 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5133 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^827) 0 := oneCut s h eq 827 5139 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5394 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^854) 0 := oneCut s h eq 854 5164 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^917) 0 := oneCut s h eq 917 5424 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^938) 0 := oneCut s h eq 938 5172 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^989) 0 := oneCut s h eq 989 1088 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^1013) 0 := oneCut s h eq 1013 5187 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^1037) 0 := oneCut s h eq 1037 1088 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5133 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5644 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 5139 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5170 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 5668 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 5172 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 1088 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 5193 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^489 ||| 2^676) 0 := pairCut s h eq 489 676 75504641 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^495 ||| 2^676) 0 := pairCut s h eq 495 676 337976321 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^507 ||| 2^676) 0 := pairCut s h eq 507 676 75504641 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^510 ||| 2^676) 0 := pairCut s h eq 510 676 75506718 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^531 ||| 2^676) 0 := pairCut s h eq 531 676 338762753 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^636 ||| 2^676) 0 := pairCut s h eq 636 676 12583104 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^675 ||| 2^676) 0 := pairCut s h eq 675 676 12583104 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^676 ||| 2^678) 0 := pairCut s h eq 678 676 12583104 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^676 ||| 2^696) 0 := pairCut s h eq 696 676 12583104 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^676 ||| 2^677) 0 := pairCut s h eq 677 676 12583104 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^676 ||| 2^698) 0 := pairCut s h eq 698 676 12583104 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^489 ||| 2^679) 0 := pairCut s h eq 489 679 8519810 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^495 ||| 2^679) 0 := pairCut s h eq 495 679 75502597 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^507 ||| 2^679) 0 := pairCut s h eq 507 679 75502601 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^510 ||| 2^679) 0 := pairCut s h eq 510 679 8519810 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^531 ||| 2^679) 0 := pairCut s h eq 531 679 338826257 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^636 ||| 2^679) 0 := pairCut s h eq 636 679 12583104 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^675 ||| 2^679) 0 := pairCut s h eq 675 679 12583104 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^678 ||| 2^679) 0 := pairCut s h eq 678 679 269291533 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^679 ||| 2^696) 0 := pairCut s h eq 696 679 12583104 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^677 ||| 2^679) 0 := pairCut s h eq 677 679 12583104 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^679 ||| 2^698) 0 := pairCut s h eq 698 679 12583104 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^697 ||| 2^1558) 0 := pairCut s h eq 1558 697 75503816 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^697 ||| 2^1570) 0 := pairCut s h eq 1570 697 71310536 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^697 ||| 2^1600) 0 := pairCut s h eq 1600 697 75503816 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^697 ||| 2^1642) 0 := pairCut s h eq 1642 697 167778316 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^697 ||| 2^1654) 0 := pairCut s h eq 1654 697 69212360 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^697 ||| 2^1747) 0 := pairCut s h eq 1747 697 71309321 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^489 ||| 2^677) 0 := pairCut s h eq 489 677 75504641 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^495 ||| 2^677) 0 := pairCut s h eq 495 677 337976321 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^507 ||| 2^677) 0 := pairCut s h eq 507 677 75504641 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^510 ||| 2^677) 0 := pairCut s h eq 510 677 75506718 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^531 ||| 2^677) 0 := pairCut s h eq 531 677 338762753 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^636 ||| 2^677) 0 := pairCut s h eq 636 677 12583104 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^675 ||| 2^677) 0 := pairCut s h eq 675 677 12583104 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^677 ||| 2^678) 0 := pairCut s h eq 678 677 12583104 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^677 ||| 2^696) 0 := pairCut s h eq 696 677 12583104 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^680 ||| 2^803) 0 := pairCut s h eq 803 680 71310530 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^680 ||| 2^833) 0 := pairCut s h eq 833 680 75503810 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^680 ||| 2^845) 0 := pairCut s h eq 845 680 75503810 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^680 ||| 2^893) 0 := pairCut s h eq 893 680 151001106 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^680 ||| 2^941) 0 := pairCut s h eq 941 680 69212354 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^680 ||| 2^1034) 0 := pairCut s h eq 1034 680 71309315 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^698 ||| 2^1747) 0 := pairCut s h eq 1747 698 71309321 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^489 ||| 2^698) 0 := pairCut s h eq 489 698 75502595 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^495 ||| 2^698) 0 := pairCut s h eq 495 698 338433029 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^507 ||| 2^698) 0 := pairCut s h eq 507 698 8913032 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^510 ||| 2^698) 0 := pairCut s h eq 510 698 8913032 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^531 ||| 2^698) 0 := pairCut s h eq 531 698 75502609 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^636 ||| 2^698) 0 := pairCut s h eq 636 698 12583104 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^675 ||| 2^698) 0 := pairCut s h eq 675 698 12583104 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^678 ||| 2^698) 0 := pairCut s h eq 678 698 12583104 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^696 ||| 2^698) 0 := pairCut s h eq 696 698 269684755 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) 0 (2^698 ||| 2^697 ||| 2^680 ||| 2^677 ||| 2^676) := propagate (add 630 (c17 s h eq) (add 627 (c16 s h eq) (add 498 (c5 s h eq) (add 612 (c15 s h eq) (add 606 (c14 s h eq) (add 732 (c32 s h eq) (add 603 (c13 s h eq) (add 726 (c31 s h eq) (add 723 (c30 s h eq) (add 594 (c12 s h eq) (add 722 (c29 s h eq) (add 720 (c27 s h eq) (add 591 (c11 s h eq) (add 585 (c10 s h eq) (add 708 (c26 s h eq) (add 702 (c25 s h eq) (add 699 (c24 s h eq) (add 687 (c23 s h eq) (add 686 (c22 s h eq) (add 684 (c20 s h eq) (add 681 (c19 s h eq) (add 552 (c9 s h eq) (add 540 (c8 s h eq) (add 534 (c7 s h eq) (add 648 (c18 s h eq) (add 516 (c6 s h eq) (add 721 (c28 s h eq) (add 685 (c21 s h eq) (add 679 (c2 s h) (add 489 (c62 s h eq) (add 495 (c63 s h eq) (add 507 (c64 s h eq) (add 510 (c65 s h eq) (add 531 (c66 s h eq) (add 636 (c67 s h eq) (add 675 (c68 s h eq) (add 678 (c69 s h eq) (add 696 (c70 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^680) 0 := propagate (add 809 (c33 s h eq) (add 938 (c38 s h eq) (add 1037 (c41 s h eq) (add 1013 (c40 s h eq) (add 848 (c35 s h eq) (add 989 (c39 s h eq) (add 917 (c37 s h eq) (add 854 (c36 s h eq) (add 827 (c34 s h eq) (add 803 (c88 s h eq) (add 833 (c89 s h eq) (add 845 (c90 s h eq) (add 893 (c91 s h eq) (add 941 (c92 s h eq) (add 1034 (c93 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) 0 (2^698 ||| 2^697 ||| 2^677) := propagate (add 630 (c17 s h eq) (add 627 (c16 s h eq) (add 498 (c5 s h eq) (add 612 (c15 s h eq) (add 606 (c14 s h eq) (add 732 (c32 s h eq) (add 603 (c13 s h eq) (add 726 (c31 s h eq) (add 723 (c30 s h eq) (add 594 (c12 s h eq) (add 722 (c29 s h eq) (add 720 (c27 s h eq) (add 591 (c11 s h eq) (add 585 (c10 s h eq) (add 708 (c26 s h eq) (add 702 (c25 s h eq) (add 699 (c24 s h eq) (add 687 (c23 s h eq) (add 686 (c22 s h eq) (add 684 (c20 s h eq) (add 681 (c19 s h eq) (add 552 (c9 s h eq) (add 680 (c105 s h eq) (add 540 (c8 s h eq) (add 534 (c7 s h eq) (add 648 (c18 s h eq) (add 516 (c6 s h eq) (add 676 (c104 s h eq) (add 489 (c51 s h eq) (add 495 (c52 s h eq) (add 507 (c53 s h eq) (add 510 (c54 s h eq) (add 531 (c55 s h eq) (add 636 (c56 s h eq) (add 675 (c57 s h eq) (add 678 (c58 s h eq) (add 696 (c59 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) 0 (2^698 ||| 2^697) := propagate (add 630 (c17 s h eq) (add 627 (c16 s h eq) (add 498 (c5 s h eq) (add 612 (c15 s h eq) (add 606 (c14 s h eq) (add 732 (c32 s h eq) (add 603 (c13 s h eq) (add 726 (c31 s h eq) (add 723 (c30 s h eq) (add 594 (c12 s h eq) (add 721 (c28 s h eq) (add 720 (c27 s h eq) (add 591 (c11 s h eq) (add 585 (c10 s h eq) (add 708 (c26 s h eq) (add 702 (c25 s h eq) (add 699 (c24 s h eq) (add 687 (c23 s h eq) (add 685 (c21 s h eq) (add 684 (c20 s h eq) (add 681 (c19 s h eq) (add 552 (c9 s h eq) (add 540 (c8 s h eq) (add 534 (c7 s h eq) (add 648 (c18 s h eq) (add 516 (c6 s h eq) (add 677 (c106 s h eq) (add 676 (c60 s h eq) (add 679 (c71 s h eq) (add 489 (c79 s h eq) (add 495 (c80 s h eq) (add 507 (c81 s h eq) (add 510 (c82 s h eq) (add 531 (c83 s h eq) (add 636 (c84 s h eq) (add 675 (c85 s h eq) (add 678 (c86 s h eq) (add 696 (c87 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1747) 0 := propagate (add 697 (c78 s h eq) (add 698 (c94 s h eq) (add 0 (c107 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^697) 0 := propagate (add 1603 (c45 s h eq) (add 1576 (c42 s h eq) (add 1738 (c48 s h eq) (add 1579 (c43 s h eq) (add 1744 (c49 s h eq) (add 1648 (c46 s h eq) (add 1747 (c108 s h eq) (add 1651 (c47 s h eq) (add 1750 (c50 s h eq) (add 1594 (c44 s h eq) (add 1558 (c73 s h eq) (add 1570 (c74 s h eq) (add 1600 (c75 s h eq) (add 1642 (c76 s h eq) (add 1654 (c77 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) 0 (2^698) := propagate (add 697 (c109 s h eq) (add 0 (c107 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^676) 0 := propagate (add 698 (c110 s h eq) (add 0 (c61 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^679) 0 := propagate (add 698 (c110 s h eq) (add 0 (c72 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^489) 0 := propagate (add 698 (c110 s h eq) (add 0 (c95 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^495) 0 := propagate (add 698 (c110 s h eq) (add 0 (c96 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^507) 0 := propagate (add 698 (c110 s h eq) (add 0 (c97 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^510) 0 := propagate (add 698 (c110 s h eq) (add 0 (c98 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^531) 0 := propagate (add 698 (c110 s h eq) (add 0 (c99 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^636) 0 := propagate (add 698 (c110 s h eq) (add 0 (c100 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^675) 0 := propagate (add 698 (c110 s h eq) (add 0 (c101 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^678) 0 := propagate (add 698 (c110 s h eq) (add 0 (c102 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^696) 0 := propagate (add 698 (c110 s h eq) (add 0 (c103 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) 0 0 := propagate (add 678 (c120 s h eq) (add 679 (c112 s h eq) (add 507 (c115 s h eq) (add 630 (c17 s h eq) (add 627 (c16 s h eq) (add 498 (c5 s h eq) (add 495 (c114 s h eq) (add 489 (c113 s h eq) (add 612 (c15 s h eq) (add 606 (c14 s h eq) (add 732 (c32 s h eq) (add 603 (c13 s h eq) (add 726 (c31 s h eq) (add 723 (c30 s h eq) (add 594 (c12 s h eq) (add 721 (c28 s h eq) (add 720 (c27 s h eq) (add 591 (c11 s h eq) (add 585 (c10 s h eq) (add 708 (c26 s h eq) (add 702 (c25 s h eq) (add 699 (c24 s h eq) (add 510 (c116 s h eq) (add 697 (c109 s h eq) (add 687 (c23 s h eq) (add 685 (c21 s h eq) (add 684 (c20 s h eq) (add 681 (c19 s h eq) (add 552 (c9 s h eq) (add 696 (c121 s h eq) (add 636 (c118 s h eq) (add 676 (c111 s h eq) (add 675 (c119 s h eq) (add 540 (c8 s h eq) (add 534 (c7 s h eq) (add 531 (c117 s h eq) (add 648 (c18 s h eq) (add 516 (c6 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c122 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x30
