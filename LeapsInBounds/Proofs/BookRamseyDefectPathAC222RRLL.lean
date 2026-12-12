module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac222RRLL : Front :=
  Front.split 4 2308 (Front.split 5 648 (Front.split 6 4364 (Front.split 7 4644 (Front.split 10 262 (Front.split 11 536 (Front.split 2 1233 (Front.split 3 2402 (Front.split 8 1113 (Front.split 9 2211 (Front.surv 32) (Front.close (Cert.unary 9 <| Cert.prune 9 5 <| Cert.prune 9 0 <| Cert.prune 9 1 <| Cert.empty 9))) (Front.close (Cert.unary 8 <| Cert.unary 9 <| Cert.prune 8 4 <| Cert.prune 9 5 <| Cert.prune 8 0 <| Cert.prune 8 3 <| Cert.empty 8))) (Front.close (Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.prune 3 11 <| Cert.prune 8 4 <| Cert.prune 9 5 <| Cert.prune 3 6 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 9 1 <| Cert.prune 3 7 <| Cert.prune 3 9 <| Cert.empty 3))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.prune 2 10 <| Cert.prune 3 11 <| Cert.prune 8 4 <| Cert.prune 9 5 <| Cert.prune 2 6 <| Cert.prune 2 7 <| Cert.empty 2))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 11 <| Cert.prune 11 4 <| Cert.prune 2 10 <| Cert.prune 8 4 <| Cert.prune 9 5 <| Cert.prune 3 7 <| Cert.prune 2 6 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 3 10 <| Cert.prune 2 7 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 11 3 <| Cert.empty 11))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 11 4 <| Cert.prune 8 4 <| Cert.prune 9 5 <| Cert.prune 10 1 <| Cert.prune 3 7 <| Cert.prune 2 6 <| Cert.prune 2 7 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 8 3 <| Cert.prune 11 0 <| Cert.prune 11 1 <| Cert.prune 3 11 <| Cert.prune 2 8 <| Cert.prune 2 9 <| Cert.prune 2 11 <| Cert.prune 10 2 <| Cert.empty 10))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 11 4 <| Cert.prune 7 5 <| Cert.prune 8 4 <| Cert.prune 9 5 <| Cert.prune 10 1 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 9 1 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 7 9 <| Cert.prune 2 7 <| Cert.prune 8 2 <| Cert.empty 8))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 6 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 11 4 <| Cert.prune 7 5 <| Cert.prune 8 4 <| Cert.prune 9 5 <| Cert.prune 10 1 <| Cert.prune 6 0 <| Cert.prune 6 1 <| Cert.prune 2 0 <| Cert.prune 3 5 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 2 11 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune 6 4 <| Cert.prune 6 5 <| Cert.empty 6))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 5 <| Cert.unary 6 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 11 4 <| Cert.prune 8 4 <| Cert.prune 10 1 <| Cert.prune 9 0 <| Cert.prune 9 1 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 2 0 <| Cert.prune 7 4 <| Cert.prune 8 0 <| Cert.prune 3 1 <| Cert.prune 2 11 <| Cert.prune 5 8 <| Cert.prune 6 4 <| Cert.prune 2 8 <| Cert.prune 5 11 <| Cert.prune 8 1 <| Cert.prune 11 0 <| Cert.prune 11 1 <| Cert.prune 3 11 <| Cert.prune 9 4 <| Cert.prune 10 0 <| Cert.prune 10 4 <| Cert.prune 3 9 <| Cert.prune 8 2 <| Cert.prune 3 8 <| Cert.prune 10 3 <| Cert.prune3 2 0 4 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune3 3 4 11 <| Cert.prune 9 3 <| Cert.prune3 5 1 11 <| Cert.branch 2 [
Cert.prune 9 2 <| Cert.prune 7 9 <| Cert.prune 5 7 <| Cert.prune 3 7 <| Cert.prune 6 3 <| Cert.prune 5 6 <| Cert.prune 10 2 <| Cert.prune3 12 2 9 <| Cert.empty 12,
Cert.prune 9 2 <| Cert.prune 5 9 <| Cert.prune 6 5 <| Cert.prune 3 6 <| Cert.prune 7 3 <| Cert.prune 10 2 <| Cert.fail [0, 1, 7, 12]]))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 6 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 10 1 <| Cert.prune 8 1 <| Cert.prune 9 0 <| Cert.prune 9 1 <| Cert.prune 6 0 <| Cert.prune 11 0 <| Cert.prune 7 0 <| Cert.prune 6 1 <| Cert.prune 11 1 <| Cert.prune 7 1 <| Cert.prune 2 0 <| Cert.prune 3 1 <| Cert.prune 8 0 <| Cert.prune 10 0 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 2 8 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 11 4 <| Cert.prune 11 5 <| Cert.branch 11 [
Cert.prune 3 11 <| Cert.prune 2 11 <| Cert.prune 5 11 <| Cert.prune 4 11 <| Cert.prune 7 11 <| Cert.prune 10 2 <| Cert.prune 10 3 <| Cert.branch 10 [
Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 8 4 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 5 6 <| Cert.prune 9 4 <| Cert.prune 5 7 <| Cert.prune3 6 4 10 <| Cert.empty 6,
Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 9 4 <| Cert.prune3 2 0 4 <| Cert.prune 6 2 <| Cert.branch 6 [
Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 8 6 <| Cert.prune 5 8 <| Cert.branch 5 [
Cert.prune 7 5 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 9 5 <| Cert.branch 2 [
Cert.prune 8 2 <| Cert.prune 3 8 <| Cert.prune 9 2 <| Cert.prune3 8 0 2 <| Cert.empty 8,
Cert.prune 8 2 <| Cert.prune 3 8 <| Cert.prune 9 2 <| Cert.prune3 8 3 5 <| Cert.empty 8],
Cert.prune 9 5 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 7 5 <| Cert.prune3 3 9 12 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.prune 8 2 <| Cert.prune3 7 2 4 <| Cert.empty 7],
Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 8 6 <| Cert.prune3 8 6 10 <| Cert.prune 2 8 <| Cert.prune 5 8 <| Cert.prune 7 2 <| Cert.prune 9 2 <| Cert.prune3 6 0 2 <| Cert.empty 6],
Cert.prune 9 4 <| Cert.prune 7 4 <| Cert.prune 5 9 <| Cert.prune 3 9 <| Cert.prune 6 4 <| Cert.prune 2 9 <| Cert.prune 5 7 <| Cert.prune3 2 0 4 <| Cert.prune 8 2 <| Cert.prune 5 8 <| Cert.prune 6 5 <| Cert.prune 7 2 <| Cert.prune 3 7 <| Cert.prune3 12 2 9 <| Cert.empty 12],
Cert.prune 5 10 <| Cert.prune 4 10 <| Cert.prune 8 5 <| Cert.prune3 5 1 10 <| Cert.prune 9 5 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 4 6 <| Cert.prune 4 7 <| Cert.prune3 3 5 10 <| Cert.empty 3,
Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune3 3 1 5 <| Cert.prune 6 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune3 10 3 5 <| Cert.empty 10]],
Cert.prune 4 11 <| Cert.prune 3 11 <| Cert.prune 2 11 <| Cert.prune 5 11 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 10 4 <| Cert.prune 10 3 <| Cert.prune3 5 1 11 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 5 6 <| Cert.prune3 6 4 11 <| Cert.empty 6,
Cert.prune 7 4 <| Cert.prune 6 4 <| Cert.prune3 7 4 11 <| Cert.empty 7],
Cert.prune 5 11 <| Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune 4 11 <| Cert.prune 9 5 <| Cert.prune 10 5 <| Cert.prune 10 2 <| Cert.branch 10 [
Cert.prune 3 10 <| Cert.prune 4 10 <| Cert.prune 9 3 <| Cert.prune3 3 1 10 <| Cert.prune 8 3 <| Cert.prune 7 3 <| Cert.prune 6 3 <| Cert.prune 2 8 <| Cert.prune 9 2 <| Cert.prune 4 9 <| Cert.prune3 5 1 3 <| Cert.prune 8 5 <| Cert.prune 4 8 <| Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune3 2 0 8 <| Cert.prune 6 2 <| Cert.prune 4 6 <| Cert.prune 7 2 <| Cert.fail [0, 1, 7, 12],
Cert.prune 4 10 <| Cert.prune 3 10 <| Cert.prune 8 4 <| Cert.prune3 4 10 11 <| Cert.prune 9 4 <| Cert.prune 7 9 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 5 7 <| Cert.prune 8 5 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune3 6 4 10 <| Cert.empty 6,
Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune3 5 4 11 <| Cert.prune 7 5 <| Cert.prune3 2 0 4 <| Cert.prune 6 2 <| Cert.branch 5 [
Cert.prune 8 5 <| Cert.prune 2 8 <| Cert.prune 6 5 <| Cert.prune 3 6 <| Cert.prune 7 2 <| Cert.prune 9 2 <| Cert.prune3 6 0 2 <| Cert.empty 6,
Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune 3 6 <| Cert.fail [4, 5, 10, 11]]]]]))

theorem verified222RRLL : pass twelve[2] survivor2Rows
    (put (put (dropRow (dropRow (allowed twelve[2] sideB[2] sideB[2]) 0 5636) 0 6404) 0 [4868]) 1 [5640]) ac222RRLL = true := by decide +kernel

#print axioms verified222RRLL
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
