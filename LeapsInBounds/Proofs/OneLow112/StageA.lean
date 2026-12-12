module
public import LeapsInBounds.Proofs.OneLow112.WalkSound
public import LeapsInBounds.Proofs.OneLow112.WalkAll
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Prefix
open LeapsInBounds.Proofs.BookRamseyOneLow112
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem stageA_ok (d : List ℕ) (h : validDeficit28 d = true) (l : isLexMinD8 d = true) :
    d ∈ surv828 := by
  have start := List.all_eq_true.mp all_rows _ (mem_deficitsFromR0 h l).1
  rw [← materialize h] at start
  have p7 : walk7 (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0) (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) = true := start
  have p8 := step7 h l p7
  have p9 := step8 h l p8
  have p10 := step9 h l p9
  have p11 := step10 h l p10
  have p12 := step11 h l p11
  have p13 := step12 h l p12
  have p14 := step13 h l p13
  have p15 := step14 h l p14
  have p16 := step15 h l p15
  have p17 := step16 h l p16
  have p18 := step17 h l p17
  have p19 := step18 h l p18
  have p20 := step19 h l p19
  have p21 := step20 h l p20
  have p22 := step21 h l p21
  have p23 := step22 h l p22
  have p24 := step23 h l p23
  have p25 := step24 h l p24
  have p26 := step25 h l p25
  have p27 := step26 h l p26
  have p28 := step27 h l p27
  exact step28 h l p28

#print axioms stageA_ok
end LeapsInBounds.Proofs.OneLow112.Prefix
