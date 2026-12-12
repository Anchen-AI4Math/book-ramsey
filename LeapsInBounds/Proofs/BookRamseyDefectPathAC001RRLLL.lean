module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac001RRLLL : Front :=
  Front.split 5 392 (Front.split 6 4376 (Front.split 7 4644 (Front.split 10 268 (Front.split 11 517 (Front.split 2 3209 (Front.split 3 1636 (Front.split 8 1123 (Front.split 9 2202 (Front.surv 21) (Front.close (Cert.unary 9 <| Cert.prune 9 4 <| Cert.prune 9 0 <| Cert.prune 9 2 <| Cert.empty 9))) (Front.close (Cert.unary 8 <| Cert.unary 9 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 8 0 <| Cert.prune 8 1 <| Cert.empty 8))) (Front.close (Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.prune 3 10 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 3 2 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 8 1 <| Cert.prune 3 8 <| Cert.empty 3))) (Front.close (Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.prune 3 10 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 2 6 <| Cert.prune 2 0 <| Cert.prune 2 11 <| Cert.prune 3 6 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 8 1 <| Cert.prune 2 7 <| Cert.prune 2 10 <| Cert.empty 2))) (Front.close (Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 11 <| Cert.prune 3 10 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 2 6 <| Cert.prune 11 0 <| Cert.prune 2 0 <| Cert.prune 3 6 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 8 1 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 3 8 <| Cert.prune 9 1 <| Cert.prune 9 3 <| Cert.prune 2 9 <| Cert.prune 2 8 <| Cert.prune 11 2 <| Cert.empty 11))) (Front.close (Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 2 6 <| Cert.prune 11 0 <| Cert.prune 3 7 <| Cert.prune 10 0 <| Cert.prune 10 1 <| Cert.prune 2 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 8 1 <| Cert.prune 3 8 <| Cert.prune 10 4 <| Cert.prune 10 5 <| Cert.empty 10))) (Front.close (Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 7 5 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 2 6 <| Cert.prune 11 0 <| Cert.prune 3 6 <| Cert.prune 10 0 <| Cert.prune 10 1 <| Cert.prune 2 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 8 1 <| Cert.prune 3 8 <| Cert.prune 10 4 <| Cert.prune 10 5 <| Cert.prune 3 10 <| Cert.prune 2 8 <| Cert.prune 2 7 <| Cert.prune 11 2 <| Cert.prune 3 2 <| Cert.prune 7 3 <| Cert.prune 9 3 <| Cert.prune3 11 0 2 <| Cert.empty 11))) (Front.close (Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 4 <| Cert.prune 7 5 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 11 0 <| Cert.prune 2 0 <| Cert.prune 10 0 <| Cert.prune 10 1 <| Cert.prune 3 5 <| Cert.prune 3 6 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 8 1 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 2 3 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.prune 10 4 <| Cert.prune 10 5 <| Cert.prune 6 2 <| Cert.prune 3 10 <| Cert.prune 2 3 <| Cert.prune 11 2 <| Cert.prune 2 10 <| Cert.prune 9 2 <| Cert.prune3 7 3 5 <| Cert.empty 7))) (Front.close (Cert.unary 3 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 4 <| Cert.prune 9 4 <| Cert.prune 11 0 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 8 1 <| Cert.prune 10 0 <| Cert.prune 7 0 <| Cert.prune 10 1 <| Cert.prune 7 1 <| Cert.prune 7 4 <| Cert.prune 9 0 <| Cert.prune 5 9 <| Cert.prune 10 4 <| Cert.prune 9 1 <| Cert.prune 8 4 <| Cert.prune 6 0 <| Cert.prune 6 1 <| Cert.prune 11 1 <| Cert.prune 11 4 <| Cert.prune 5 10 <| Cert.prune 2 8 <| Cert.prune 10 5 <| Cert.prune 2 10 <| Cert.branch 9 [
Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune 7 2 <| Cert.prune 5 7 <| Cert.prune 8 5 <| Cert.branch 7 [
Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 6 3 <| Cert.prune 8 2 <| Cert.prune 5 6 <| Cert.prune 11 2 <| Cert.prune3 10 6 8 <| Cert.prune 3 10 <| Cert.prune 5 10 <| Cert.prune 11 3 <| Cert.prune3 10 3 5 <| Cert.empty 10,
Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune 6 3 <| Cert.prune 5 6 <| Cert.prune 11 2 <| Cert.prune3 10 2 8 <| Cert.prune 3 10 <| Cert.prune 5 3 <| Cert.prune 11 3 <| Cert.prune3 7 3 5 <| Cert.empty 7,
Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.branch 2 [
Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 11 2 <| Cert.branch 3 [
Cert.prune 5 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune3 7 3 5 <| Cert.empty 7,
Cert.prune 5 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune3 7 3 5 <| Cert.empty 7],
Cert.prune 11 2 <| Cert.prune 3 11 <| Cert.prune 5 11 <| Cert.prune 6 2 <| Cert.prune3 11 0 2 <| Cert.empty 11]]],
Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.branch 10 [
Cert.prune 3 10 <| Cert.prune 5 10 <| Cert.prune 11 3 <| Cert.branch 11 [
Cert.prune 5 11 <| Cert.prune 2 11 <| Cert.prune 6 5 <| Cert.prune 2 6 <| Cert.prune 3 2 <| Cert.prune 7 3 <| Cert.prune 3 6 <| Cert.prune 8 3 <| Cert.prune 5 7 <| Cert.prune3 3 0 2 <| Cert.empty 3,
Cert.prune 2 11 <| Cert.prune 5 11 <| Cert.prune 3 2 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune3 11 5 9 <| Cert.empty 11],
Cert.prune 5 10 <| Cert.prune 3 10 <| Cert.prune 8 5 <| Cert.prune 11 5 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 3 6 <| Cert.prune 7 5 <| Cert.prune 3 7 <| Cert.prune 2 6 <| Cert.prune 2 3 <| Cert.prune 8 2 <| Cert.prune 11 2 <| Cert.prune3 9 3 7 <| Cert.empty 9,
Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune3 3 5 10 <| Cert.prune 6 3 <| Cert.prune 2 6 <| Cert.prune 7 2 <| Cert.prune 3 7 <| Cert.prune3 2 5 10 <| Cert.empty 2]]]))

theorem verified001RRLLL : pass twelve[0] survivor0Rows
    (put (put (put (dropRow (dropRow (allowed twelve[0] sideA[0] sideA[1]) 0 4868) 0 5636) 0 [6404]) 1 [4880]) 4 [578]) ac001RRLLL = true := by decide +kernel

#print axioms verified001RRLLL
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
