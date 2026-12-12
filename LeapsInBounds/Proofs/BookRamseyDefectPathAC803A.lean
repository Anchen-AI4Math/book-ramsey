module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables68

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac803A : Front :=
  Front.close (Cert.unary 1 <| Cert.unary 5 <| Cert.unary 6 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 7 12 <| Cert.prune 6 12 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune 3 1 <| Cert.prune 0 6 <| Cert.prune 0 7 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 4 6 <| Cert.prune 4 7 <| Cert.prune 4 10 <| Cert.prune 4 11 <| Cert.prune 5 10 <| Cert.prune 5 11 <| Cert.branch 4 [
Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 5 8 <| Cert.branch 1 [
Cert.prune 9 1 <| Cert.prune 3 1 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 6 7 <| Cert.empty 6,
Cert.prune 3 1 <| Cert.prune 9 1 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 6 7 <| Cert.empty 6,
Cert.prune 3 1 <| Cert.prune 9 1 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 5 1 <| Cert.prune 2 1 <| Cert.prune 2 3 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 5 7 <| Cert.prune3 12 6 7 <| Cert.empty 12,
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 9 3 <| Cert.prune 8 3 <| Cert.prune 5 7 <| Cert.prune 9 8 <| Cert.prune 5 9 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune 0 2 <| Cert.prune3 9 1 5 <| Cert.empty 9,
Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 5 7 <| Cert.prune 9 5 <| Cert.prune 3 2 <| Cert.prune 0 2 <| Cert.prune3 5 1 6 <| Cert.empty 5],
Cert.prune 3 1 <| Cert.prune 9 1 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 5 1 <| Cert.prune 3 7 <| Cert.prune 2 1 <| Cert.prune 2 7 <| Cert.prune 2 3 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 5 7 <| Cert.prune 9 5 <| Cert.prune 2 9 <| Cert.prune 3 2 <| Cert.prune 0 2 <| Cert.prune3 5 1 7 <| Cert.empty 5,
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 3 7 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 9 3 <| Cert.prune 2 3 <| Cert.prune 8 3 <| Cert.prune 5 7 <| Cert.prune 9 8 <| Cert.prune 5 9 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune 0 2 <| Cert.prune3 9 1 5 <| Cert.empty 9,
Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 5 7 <| Cert.prune3 12 6 7 <| Cert.empty 12]],
Cert.prune 9 4 <| Cert.prune 8 4 <| Cert.prune 5 9 <| Cert.branch 1 [
Cert.prune 3 1 <| Cert.prune 8 1 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 6 7 <| Cert.empty 6,
Cert.prune 8 1 <| Cert.prune 3 1 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 6 7 <| Cert.empty 6,
Cert.prune 3 1 <| Cert.prune 8 1 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 9 1 <| Cert.prune 5 1 <| Cert.prune 2 1 <| Cert.prune 2 3 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 5 7 <| Cert.prune3 12 6 7 <| Cert.empty 12,
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 5 7 <| Cert.prune 8 9 <| Cert.prune 5 8 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune 0 2 <| Cert.prune3 8 1 5 <| Cert.empty 8,
Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 5 7 <| Cert.prune 8 5 <| Cert.prune 3 2 <| Cert.prune 0 2 <| Cert.prune3 5 1 6 <| Cert.empty 5],
Cert.prune 3 1 <| Cert.prune 8 1 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 9 1 <| Cert.prune 5 1 <| Cert.prune 3 7 <| Cert.prune 2 1 <| Cert.prune 2 7 <| Cert.prune 2 3 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 5 7 <| Cert.prune 8 5 <| Cert.prune 2 8 <| Cert.prune 3 2 <| Cert.prune 0 2 <| Cert.prune3 5 1 7 <| Cert.empty 5,
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 3 7 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 8 3 <| Cert.prune 2 3 <| Cert.prune 9 3 <| Cert.prune 5 7 <| Cert.prune 8 9 <| Cert.prune 5 8 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune 0 2 <| Cert.prune3 8 1 5 <| Cert.empty 8,
Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 5 7 <| Cert.prune3 12 6 7 <| Cert.empty 12]]])

theorem verified803A : pass twelve[8] survivor8Rows
    (allowed twelve[8] sideF[0] sideB[3]) ac803A = true := by decide +kernel

#print axioms verified803A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
