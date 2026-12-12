module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables68

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac811RLL : Front :=
  Front.split 5 1288 (Front.split 6 4364 (Front.split 7 5130 (Front.split 10 164 (Front.split 11 518 (Front.split 1 2444 (Front.split 2 3139 (Front.split 3 738 (Front.split 8 611 (Front.split 9 2329 (Front.surv 3) (Front.close (Cert.unary 9 <| Cert.prune 9 4 <| Cert.prune 9 0 <| Cert.prune 9 3 <| Cert.empty 9))) (Front.close (Cert.unary 9 <| Cert.prune 8 0 <| Cert.prune 9 4 <| Cert.prune 8 1 <| Cert.prune 4 8 <| Cert.empty 4))) (Front.close (Cert.unary 3 <| Cert.unary 9 <| Cert.prune 8 0 <| Cert.prune 9 4 <| Cert.prune 3 1 <| Cert.prune 3 7 <| Cert.prune 3 10 <| Cert.empty 3))) (Front.close (Cert.unary 3 <| Cert.unary 9 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 9 4 <| Cert.prune 3 1 <| Cert.prune 3 7 <| Cert.prune 2 1 <| Cert.prune 8 1 <| Cert.prune 9 0 <| Cert.prune 3 10 <| Cert.prune 9 3 <| Cert.prune 2 6 <| Cert.prune 2 7 <| Cert.empty 2))) (Front.close (Cert.unary 1 <| Cert.unary 3 <| Cert.unary 9 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 1 11 <| Cert.prune 9 4 <| Cert.prune 3 6 <| Cert.prune 3 7 <| Cert.prune 1 6 <| Cert.prune 8 4 <| Cert.prune 2 6 <| Cert.prune 9 0 <| Cert.prune 2 7 <| Cert.prune 9 1 <| Cert.prune 1 7 <| Cert.prune 3 1 <| Cert.prune 3 10 <| Cert.prune 8 1 <| Cert.prune3 11 1 2 <| Cert.empty 11))) (Front.close (Cert.unary 1 <| Cert.unary 3 <| Cert.unary 9 <| Cert.unary 11 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 9 4 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 3 7 <| Cert.prune 11 0 <| Cert.prune 8 4 <| Cert.prune 2 6 <| Cert.prune 9 0 <| Cert.prune 1 10 <| Cert.prune 11 4 <| Cert.prune 11 5 <| Cert.prune 2 7 <| Cert.prune 3 11 <| Cert.prune 1 3 <| Cert.prune 9 1 <| Cert.prune 1 0 <| Cert.prune 1 7 <| Cert.empty 1))) (Front.close (Cert.unary 1 <| Cert.unary 3 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 10 5 <| Cert.prune 9 4 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 3 7 <| Cert.prune 11 0 <| Cert.prune 2 10 <| Cert.prune 2 7 <| Cert.empty 2))) (Front.close (Cert.unary 1 <| Cert.unary 3 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 10 5 <| Cert.prune 9 4 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 7 0 <| Cert.prune 11 0 <| Cert.prune 8 4 <| Cert.prune 2 6 <| Cert.prune 9 0 <| Cert.prune 7 4 <| Cert.prune 7 5 <| Cert.prune 11 4 <| Cert.prune 11 5 <| Cert.prune 3 10 <| Cert.prune 10 0 <| Cert.prune 1 0 <| Cert.prune 2 7 <| Cert.prune 9 2 <| Cert.prune 3 8 <| Cert.branch 2 [
Cert.prune 11 2 <| Cert.prune 1 11 <| Cert.prune 3 11 <| Cert.prune 10 2 <| Cert.prune3 7 2 10 <| Cert.prune 1 7 <| Cert.prune 3 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 8 9 <| Cert.empty 8,
Cert.prune 1 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 1 10 <| Cert.prune 3 2 <| Cert.prune 11 1 <| Cert.prune 3 11 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune3 1 5 10 <| Cert.empty 1]))) (Front.close (Cert.unary 1 <| Cert.unary 3 <| Cert.unary 6 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 10 5 <| Cert.prune 9 4 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 11 0 <| Cert.prune 8 4 <| Cert.prune 9 0 <| Cert.prune 6 4 <| Cert.prune 6 5 <| Cert.prune 1 6 <| Cert.prune 7 4 <| Cert.prune 7 5 <| Cert.prune 11 4 <| Cert.prune 11 5 <| Cert.prune 3 5 <| Cert.prune 3 10 <| Cert.prune 10 0 <| Cert.prune 1 0 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.branch 6 [
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 1 2 <| Cert.prune 9 2 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.prune 11 3 <| Cert.prune3 1 3 5 <| Cert.prune 2 1 <| Cert.prune 7 1 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.fail [0, 1, 2, 6],
Cert.prune 1 8 <| Cert.prune 9 8 <| Cert.prune 3 9 <| Cert.prune 7 3 <| Cert.prune 11 3 <| Cert.prune3 10 3 5 <| Cert.empty 10],
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 10 2 <| Cert.prune 1 10 <| Cert.prune 11 2 <| Cert.prune 1 3 <| Cert.prune 3 1 <| Cert.prune3 7 5 10 <| Cert.prune 1 7 <| Cert.prune 3 1 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.prune 9 2 <| Cert.prune 11 1 <| Cert.prune3 10 2 7 <| Cert.empty 10]))) (Front.close (Cert.unary 1 <| Cert.unary 3 <| Cert.unary 5 <| Cert.unary 6 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 9 4 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 8 4 <| Cert.prune 5 8 <| Cert.prune 9 0 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 1 0 <| Cert.prune 10 5 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 5 9 <| Cert.prune 11 5 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 9 8 <| Cert.prune 1 9 <| Cert.prune 6 8 <| Cert.branch 9 [
Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 7 3 <| Cert.prune 1 3 <| Cert.prune3 11 2 9 <| Cert.empty 11,
Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune3 6 8 9 <| Cert.prune3 11 8 9 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 7 5 <| Cert.prune 2 6 <| Cert.prune 11 5 <| Cert.prune 7 1 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.branch 1 [
Cert.prune 3 1 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune3 3 1 2 <| Cert.empty 3,
Cert.prune 3 1 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune3 3 1 2 <| Cert.empty 3],
Cert.prune 7 5 <| Cert.prune 6 5 <| Cert.prune 11 5 <| Cert.branch 6 [
Cert.prune 3 6 <| Cert.prune 1 6 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.prune 1 2 <| Cert.prune 1 7 <| Cert.empty 1,
Cert.prune 2 6 <| Cert.prune 7 2 <| Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune3 10 2 7 <| Cert.empty 10,
Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 7 1 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.branch 1 [
Cert.prune 10 1 <| Cert.prune 3 10 <| Cert.prune 11 1 <| Cert.prune3 3 1 2 <| Cert.empty 3,
Cert.prune 10 1 <| Cert.prune 3 10 <| Cert.prune 11 1 <| Cert.prune3 3 1 2 <| Cert.empty 3]],
Cert.prune 11 5 <| Cert.prune 7 5 <| Cert.prune 1 11 <| Cert.prune 3 11 <| Cert.prune 2 11 <| Cert.prune 6 5 <| Cert.prune3 11 5 9 <| Cert.empty 11]],
Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 9 8 <| Cert.prune 3 9 <| Cert.prune 6 8 <| Cert.branch 9 [
Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune3 6 8 9 <| Cert.prune3 11 8 9 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 1 6 <| Cert.prune 3 5 <| Cert.prune 7 5 <| Cert.prune 2 6 <| Cert.prune 11 5 <| Cert.prune 7 1 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune3 8 5 6 <| Cert.empty 8,
Cert.prune 3 5 <| Cert.prune 7 5 <| Cert.prune 6 3 <| Cert.prune 11 5 <| Cert.prune 7 3 <| Cert.branch 3 [
Cert.prune 11 3 <| Cert.prune 1 11 <| Cert.prune 10 1 <| Cert.prune 2 10 <| Cert.prune 2 11 <| Cert.prune3 1 9 11 <| Cert.empty 1,
Cert.prune 10 3 <| Cert.prune 1 10 <| Cert.prune 11 1 <| Cert.prune 2 10 <| Cert.prune 2 11 <| Cert.prune3 6 3 8 <| Cert.prune 1 6 <| Cert.prune 2 1 <| Cert.prune 7 1 <| Cert.prune3 3 1 2 <| Cert.empty 3],
Cert.prune 11 5 <| Cert.prune 7 5 <| Cert.prune 1 11 <| Cert.prune 3 5 <| Cert.prune 2 11 <| Cert.prune 6 5 <| Cert.prune3 3 5 8 <| Cert.prune 7 3 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 1 3 <| Cert.prune 2 10 <| Cert.prune 6 3 <| Cert.prune3 6 3 8 <| Cert.prune 1 6 <| Cert.prune 2 1 <| Cert.prune 7 1 <| Cert.prune3 10 1 2 <| Cert.empty 10,
Cert.prune 6 3 <| Cert.prune 1 3 <| Cert.prune 2 6 <| Cert.prune 10 3 <| Cert.prune3 1 3 5 <| Cert.prune 2 1 <| Cert.prune 7 1 <| Cert.prune 10 1 <| Cert.prune3 10 3 7 <| Cert.empty 10]],
Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 7 1 <| Cert.prune 3 1 <| Cert.prune3 11 2 9 <| Cert.empty 11]]))

theorem verified811RLL : pass twelve[8] survivor8Rows
    (put (put (dropRow (allowed twelve[8] sideF[1] sideB[1]) 4 4352) 4 [4608]) 0 [4868]) ac811RLL = true := by decide +kernel

#print axioms verified811RLL
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
