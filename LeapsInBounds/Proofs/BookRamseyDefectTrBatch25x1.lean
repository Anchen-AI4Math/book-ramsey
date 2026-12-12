module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch25x1
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 25) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8724288080)
include s h in
private theorem c0 : Cut (present s) 0 (2^722 ||| 2^721 ||| 2^698 ||| 2^697 ||| 2^686 ||| 2^685 ||| 2^680 ||| 2^679 ||| 2^677 ||| 2^676) := twoCut s h 0 1 2 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 (2^1034 ||| 2^1032 ||| 2^938 ||| 2^936 ||| 2^854 ||| 2^852 ||| 2^848 ||| 2^846 ||| 2^845 ||| 2^843) := twoCut s h 1 0 2 (by decide +kernel)
include s h eq in
private theorem c2 : Cut (present s) (2^676) 0 := oneCut s h eq 676 4110 (by decide +kernel)
include s h eq in
private theorem c3 : Cut (present s) (2^677) 0 := oneCut s h eq 677 4110 (by decide +kernel)
include s h eq in
private theorem c4 : Cut (present s) (2^679) 0 := oneCut s h eq 679 5158 (by decide +kernel)
include s h eq in
private theorem c5 : Cut (present s) (2^680) 0 := oneCut s h eq 680 5158 (by decide +kernel)
include s h eq in
private theorem c6 : Cut (present s) (2^685) 0 := oneCut s h eq 685 132 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^686) 0 := oneCut s h eq 686 132 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^697) 0 := oneCut s h eq 697 5704 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^721) 0 := oneCut s h eq 721 4110 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^722) 0 := oneCut s h eq 722 4110 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^843) 0 := oneCut s h eq 843 4134 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^845) 0 := oneCut s h eq 845 4134 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^846) 0 := oneCut s h eq 846 258 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^848) 0 := oneCut s h eq 848 258 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5134 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^854) 0 := oneCut s h eq 854 5134 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^936) 0 := oneCut s h eq 936 5680 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^1032) 0 := oneCut s h eq 1032 4134 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^1034) 0 := oneCut s h eq 1034 4134 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^698 ||| 2^938) 0 := pairCut s h eq 938 698 268898311 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) 0 (2^698) := propagate (add 722 (c10 s h eq) (add 697 (c8 s h eq) (add 721 (c9 s h eq) (add 686 (c7 s h eq) (add 685 (c6 s h eq) (add 680 (c5 s h eq) (add 679 (c4 s h eq) (add 677 (c3 s h eq) (add 676 (c2 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) 0 (2^938) := propagate (add 1034 (c19 s h eq) (add 848 (c14 s h eq) (add 846 (c13 s h eq) (add 845 (c12 s h eq) (add 843 (c11 s h eq) (add 852 (c15 s h eq) (add 854 (c16 s h eq) (add 936 (c17 s h eq) (add 1032 (c18 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) 0 0 := propagate (add 938 (c22 s h eq) (add 698 (c21 s h eq) (add 0 (c20 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
theorem close : False := c23 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch25x1
