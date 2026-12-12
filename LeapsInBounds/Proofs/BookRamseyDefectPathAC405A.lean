module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac405A : Front :=
  Front.close (Cert.unary 1 <| Cert.unary 2 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 0 12 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 8 12 <| Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 3 12 <| Cert.prune 1 12 <| Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune 3 9 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 9 3 <| Cert.prune 1 9 <| Cert.branch 9 [
Cert.prune 0 9 <| Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.branch 0 [
Cert.prune 8 0 <| Cert.prune 3 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.branch 2 [
Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune 3 8 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 5 2 <| Cert.prune 1 6 <| Cert.prune 1 7 <| Cert.prune3 5 2 3 <| Cert.prune 8 5 <| Cert.prune 4 8 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune3 5 2 8 <| Cert.empty 5,
Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 8 2 <| Cert.prune 7 2 <| Cert.prune 5 2 <| Cert.prune 1 6 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune3 3 0 2 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 1 7 <| Cert.prune3 5 2 3 <| Cert.prune 7 5 <| Cert.prune 4 7 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune3 6 2 7 <| Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 8 5 <| Cert.prune 4 8 <| Cert.prune3 8 2 5 <| Cert.empty 8,
Cert.prune 7 2 <| Cert.prune 3 7 <| Cert.prune 8 2 <| Cert.prune 6 2 <| Cert.prune 5 2 <| Cert.prune 1 7 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune3 3 0 2 <| Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune 1 6 <| Cert.prune3 5 2 3 <| Cert.prune 6 5 <| Cert.prune 4 6 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune3 7 2 6 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune 8 5 <| Cert.prune 4 8 <| Cert.prune3 8 2 5 <| Cert.empty 8],
Cert.prune 8 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 1 10 <| Cert.prune3 10 0 9 <| Cert.empty 10,
Cert.prune 8 0 <| Cert.prune 11 0 <| Cert.prune 10 0 <| Cert.prune 1 11 <| Cert.prune3 11 0 9 <| Cert.empty 11],
Cert.prune 3 9 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 8 2 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 4 8 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.prune 5 2 <| Cert.prune 3 8 <| Cert.prune 5 8 <| Cert.prune 6 8 <| Cert.prune 7 6 <| Cert.prune 8 7 <| Cert.empty 8,
Cert.prune 3 9 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.branch 2 [
Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune 3 2 <| Cert.prune 0 6 <| Cert.prune 0 7 <| Cert.prune 5 2 <| Cert.prune 6 3 <| Cert.prune 7 3 <| Cert.prune 1 6 <| Cert.prune 1 7 <| Cert.prune3 10 2 9 <| Cert.prune3 11 2 9 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 5 10 <| Cert.prune 0 3 <| Cert.prune 1 10 <| Cert.prune 11 0 <| Cert.prune3 10 3 9 <| Cert.empty 10,
Cert.prune 11 3 <| Cert.prune 10 3 <| Cert.prune 5 11 <| Cert.prune 0 3 <| Cert.prune 1 11 <| Cert.prune 10 0 <| Cert.prune3 11 3 9 <| Cert.empty 11],
Cert.prune 6 2 <| Cert.prune 3 2 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 7 2 <| Cert.prune 0 7 <| Cert.prune 0 6 <| Cert.prune 5 2 <| Cert.prune 6 3 <| Cert.prune 1 6 <| Cert.prune 1 7 <| Cert.prune3 10 2 9 <| Cert.prune3 11 2 9 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 5 10 <| Cert.prune 1 10 <| Cert.prune3 10 3 9 <| Cert.empty 10,
Cert.prune 11 3 <| Cert.prune 10 3 <| Cert.prune 5 11 <| Cert.prune 1 11 <| Cert.prune3 11 3 9 <| Cert.empty 11],
Cert.prune 7 2 <| Cert.prune 3 2 <| Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune 6 2 <| Cert.prune 0 6 <| Cert.prune 0 7 <| Cert.prune 5 2 <| Cert.prune 7 3 <| Cert.prune 1 6 <| Cert.prune 1 7 <| Cert.prune3 10 2 9 <| Cert.prune3 11 2 9 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 5 10 <| Cert.prune 1 10 <| Cert.prune3 10 3 9 <| Cert.empty 10,
Cert.prune 11 3 <| Cert.prune 10 3 <| Cert.prune 5 11 <| Cert.prune 1 11 <| Cert.prune3 11 3 9 <| Cert.empty 11]]])

theorem verified405A : pass twelve[4] survivor4Rows
    (allowed twelve[4] sideC[0] sideC[5]) ac405A = true := by decide +kernel

#print axioms verified405A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
