module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x4
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 17) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 202123332)
include s h in
private theorem c0 : Cut (present s) 0 15779788120757327783552185883139624980685597006697013687563645228283523017025337350193946001720172589691756816856395517331113065991450645065961011907445450742495545589502439497924901245307447317771512518742220492322652450509091677813397507001209067612588694263689602071722449165791536039359156444884731633555622233100423995322600085345002231198660242204749180692420803544595227633158427887768681312064379953801829431718423867521575475149031250219279789784988473081368241821694094170213901204392493529186913897403774625945276585790788917766660549265124034215739121465908490020273950426819644175394937086957420806144 := twoCut s h 0 0 1 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 15779788120757327783552185883139624980685597006697013687563645228283523017025337350193946001720172589691756816856395517331113065991450645065961011907445450742495545589502439497924901245307447317771512518742220492322652450509091677813397507001209067612588694263689602071722449165791536039359156444884731633555622233100423995322600085345002231198660242204749180692420803544595227633158427887768681312064379953804337659973480426849292774554548889696795172570163720022643517099635257187981550108789671850933295299997055454161326871859416637524963082423724659373650728720906902764996753560932239568539919794307659202560 := twoCut s h 0 0 2 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 (2^680 ||| 2^679 ||| 2^536 ||| 2^535 ||| 2^512 ||| 2^511 ||| 2^500 ||| 2^499 ||| 2^491 ||| 2^490) := twoCut s h 0 1 2 (by decide +kernel)
include s h eq in
private theorem c3 : Cut (present s) (2^405) 0 := oneCut s h eq 405 129 (by decide +kernel)
include s h eq in
private theorem c4 : Cut (present s) (2^417) 0 := oneCut s h eq 417 129 (by decide +kernel)
include s h eq in
private theorem c5 : Cut (present s) (2^426) 0 := oneCut s h eq 426 132 (by decide +kernel)
include s h eq in
private theorem c6 : Cut (present s) (2^441) 0 := oneCut s h eq 441 129 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^450) 0 := oneCut s h eq 450 132 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^462) 0 := oneCut s h eq 462 5336 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^489) 0 := oneCut s h eq 489 129 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^490) 0 := oneCut s h eq 490 129 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^491) 0 := oneCut s h eq 491 129 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^495) 0 := oneCut s h eq 495 129 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^498) 0 := oneCut s h eq 498 132 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^499) 0 := oneCut s h eq 499 132 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^500) 0 := oneCut s h eq 500 132 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^501) 0 := oneCut s h eq 501 129 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^507) 0 := oneCut s h eq 507 129 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^510) 0 := oneCut s h eq 510 5224 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^511) 0 := oneCut s h eq 511 5224 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^512) 0 := oneCut s h eq 512 5224 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^513) 0 := oneCut s h eq 513 129 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^516) 0 := oneCut s h eq 516 132 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^522) 0 := oneCut s h eq 522 132 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^531) 0 := oneCut s h eq 531 129 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^537) 0 := oneCut s h eq 537 129 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^540) 0 := oneCut s h eq 540 132 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^546) 0 := oneCut s h eq 546 132 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5176 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^558) 0 := oneCut s h eq 558 5176 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^585) 0 := oneCut s h eq 585 129 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^594) 0 := oneCut s h eq 594 132 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^606) 0 := oneCut s h eq 606 72 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^630) 0 := oneCut s h eq 630 192 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^675) 0 := oneCut s h eq 675 129 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^678) 0 := oneCut s h eq 678 192 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^679) 0 := oneCut s h eq 679 192 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^680) 0 := oneCut s h eq 680 192 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^681) 0 := oneCut s h eq 681 129 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^684) 0 := oneCut s h eq 684 132 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^696) 0 := oneCut s h eq 696 72 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^702) 0 := oneCut s h eq 702 72 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^720) 0 := oneCut s h eq 720 192 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^726) 0 := oneCut s h eq 726 192 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 129 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^534 ||| 2^535) 0 := pairCut s h eq 535 534 273223753 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^534 ||| 2^536) 0 := pairCut s h eq 536 534 273223753 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^535 ||| 2^536) 0 := pairCut s h eq 536 535 273223753 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^536) 0 := propagate (add 513 (c21 s h eq) (add 516 (c22 s h eq) (add 522 (c23 s h eq) (add 531 (c24 s h eq) (add 405 (c3 s h eq) (add 2037 (c44 s h eq) (add 726 (c43 s h eq) (add 537 (c25 s h eq) (add 540 (c26 s h eq) (add 417 (c4 s h eq) (add 546 (c27 s h eq) (add 675 (c34 s h eq) (add 678 (c35 s h eq) (add 679 (c36 s h eq) (add 552 (c28 s h eq) (add 681 (c38 s h eq) (add 426 (c5 s h eq) (add 684 (c39 s h eq) (add 558 (c29 s h eq) (add 696 (c40 s h eq) (add 441 (c6 s h eq) (add 702 (c41 s h eq) (add 450 (c7 s h eq) (add 585 (c30 s h eq) (add 462 (c8 s h eq) (add 720 (c42 s h eq) (add 594 (c31 s h eq) (add 630 (c33 s h eq) (add 606 (c32 s h eq) (add 489 (c9 s h eq) (add 490 (c10 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 499 (c14 s h eq) (add 511 (c19 s h eq) (add 501 (c16 s h eq) (add 510 (c18 s h eq) (add 507 (c17 s h eq) (add 534 (c46 s h eq) (add 535 (c47 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) 0 (2^535) := propagate (add 536 (c48 s h eq) (add 511 (c19 s h eq) (add 500 (c15 s h eq) (add 499 (c14 s h eq) (add 491 (c11 s h eq) (add 490 (c10 s h eq) (add 680 (c37 s h eq) (add 679 (c36 s h eq) (add 512 (c20 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) 0 (2^534) := propagate (add 536 (c48 s h eq) (add 507 (c17 s h eq) (add 501 (c16 s h eq) (add 510 (c18 s h eq) (add 500 (c15 s h eq) (add 498 (c13 s h eq) (add 495 (c12 s h eq) (add 491 (c11 s h eq) (add 489 (c9 s h eq) (add 606 (c32 s h eq) (add 630 (c33 s h eq) (add 594 (c31 s h eq) (add 720 (c42 s h eq) (add 462 (c8 s h eq) (add 585 (c30 s h eq) (add 450 (c7 s h eq) (add 702 (c41 s h eq) (add 441 (c6 s h eq) (add 696 (c40 s h eq) (add 558 (c29 s h eq) (add 684 (c39 s h eq) (add 426 (c5 s h eq) (add 681 (c38 s h eq) (add 552 (c28 s h eq) (add 680 (c37 s h eq) (add 678 (c35 s h eq) (add 675 (c34 s h eq) (add 546 (c27 s h eq) (add 417 (c4 s h eq) (add 540 (c26 s h eq) (add 537 (c25 s h eq) (add 726 (c43 s h eq) (add 2037 (c44 s h eq) (add 405 (c3 s h eq) (add 531 (c24 s h eq) (add 522 (c23 s h eq) (add 516 (c22 s h eq) (add 513 (c21 s h eq) (add 512 (c20 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) 0 0 := propagate (add 535 (c49 s h eq) (add 534 (c50 s h eq) (add 0 (c45 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
theorem close : False := c51 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch17x4
