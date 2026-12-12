module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac455A : Front :=
  Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 0 12 <| Cert.prune 1 12 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 2 12 <| Cert.prune 8 12 <| Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.branch 3 [
Cert.prune 8 3 <| Cert.prune 6 3 <| Cert.prune 7 3 <| Cert.prune 9 3 <| Cert.prune 2 9 <| Cert.prune 0 9 <| Cert.prune 1 9 <| Cert.prune 4 3 <| Cert.prune 5 3 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 0 1 <| Cert.empty 0,
Cert.prune 8 3 <| Cert.prune 6 3 <| Cert.prune 7 3 <| Cert.prune 2 8 <| Cert.prune 9 3 <| Cert.prune 4 3 <| Cert.prune 5 3 <| Cert.prune 0 6 <| Cert.prune 0 7 <| Cert.prune 1 6 <| Cert.prune 1 7 <| Cert.prune 6 7 <| Cert.prune 2 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 9 2 <| Cert.prune 0 2 <| Cert.prune 1 2 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 1 2 <| Cert.prune 11 0 <| Cert.prune 11 1 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune3 9 2 11 <| Cert.empty 9,
Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 0 2 <| Cert.prune 1 2 <| Cert.prune 10 0 <| Cert.prune 10 1 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune3 9 2 10 <| Cert.empty 9],
Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune 7 3 <| Cert.prune 9 3 <| Cert.prune 4 3 <| Cert.prune 5 3 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 8 6 <| Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 2 8 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 9 2 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 1 2 <| Cert.prune3 0 2 12 <| Cert.prune3 1 2 12 <| Cert.branch 9 [
Cert.prune 0 9 <| Cert.prune 8 0 <| Cert.prune 7 0 <| Cert.prune 11 0 <| Cert.prune 1 8 <| Cert.prune 7 1 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune 10 0 <| Cert.prune3 11 0 9 <| Cert.empty 11,
Cert.prune 1 9 <| Cert.prune 8 1 <| Cert.prune 7 1 <| Cert.prune 11 1 <| Cert.prune 0 8 <| Cert.prune 7 0 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune 10 1 <| Cert.prune3 11 1 9 <| Cert.empty 11],
Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 0 2 <| Cert.prune 1 2 <| Cert.prune3 0 2 12 <| Cert.prune3 1 2 12 <| Cert.branch 9 [
Cert.prune 0 9 <| Cert.prune 8 0 <| Cert.prune 7 0 <| Cert.prune 10 0 <| Cert.prune 1 8 <| Cert.prune 7 1 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune 11 0 <| Cert.prune3 10 0 9 <| Cert.empty 10,
Cert.prune 1 9 <| Cert.prune 8 1 <| Cert.prune 7 1 <| Cert.prune 10 1 <| Cert.prune 0 8 <| Cert.prune 7 0 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune 11 1 <| Cert.prune3 10 1 9 <| Cert.empty 10]],
Cert.prune 4 6 <| Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 8 6 <| Cert.prune3 4 3 6 <| Cert.empty 4,
Cert.prune 5 6 <| Cert.prune 2 6 <| Cert.prune 4 6 <| Cert.prune 8 6 <| Cert.prune3 5 3 6 <| Cert.empty 5],
Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 6 3 <| Cert.prune 9 3 <| Cert.prune 4 3 <| Cert.prune 5 3 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.branch 7 [
Cert.prune 2 7 <| Cert.prune 8 7 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune 6 7 <| Cert.prune 2 8 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 9 2 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 1 2 <| Cert.prune3 0 2 12 <| Cert.prune3 1 2 12 <| Cert.branch 9 [
Cert.prune 0 9 <| Cert.prune 8 0 <| Cert.prune 6 0 <| Cert.prune 11 0 <| Cert.prune 1 8 <| Cert.prune 6 1 <| Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 10 0 <| Cert.prune3 11 0 9 <| Cert.empty 11,
Cert.prune 1 9 <| Cert.prune 8 1 <| Cert.prune 6 1 <| Cert.prune 11 1 <| Cert.prune 0 8 <| Cert.prune 6 0 <| Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 10 1 <| Cert.prune3 11 1 9 <| Cert.empty 11],
Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 0 2 <| Cert.prune 1 2 <| Cert.prune3 0 2 12 <| Cert.prune3 1 2 12 <| Cert.branch 9 [
Cert.prune 0 9 <| Cert.prune 8 0 <| Cert.prune 6 0 <| Cert.prune 10 0 <| Cert.prune 1 8 <| Cert.prune 6 1 <| Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 11 0 <| Cert.prune3 10 0 9 <| Cert.empty 10,
Cert.prune 1 9 <| Cert.prune 8 1 <| Cert.prune 6 1 <| Cert.prune 10 1 <| Cert.prune 0 8 <| Cert.prune 6 0 <| Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 11 1 <| Cert.prune3 10 1 9 <| Cert.empty 10]],
Cert.prune 4 7 <| Cert.prune 2 7 <| Cert.prune 5 7 <| Cert.prune 8 7 <| Cert.prune3 4 3 7 <| Cert.empty 4,
Cert.prune 5 7 <| Cert.prune 2 7 <| Cert.prune 4 7 <| Cert.prune 8 7 <| Cert.prune3 5 3 7 <| Cert.empty 5]])

theorem verified455A : pass twelve[4] survivor4Rows
    (allowed twelve[4] sideC[5] sideC[5]) ac455A = true := by decide +kernel

#print axioms verified455A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
