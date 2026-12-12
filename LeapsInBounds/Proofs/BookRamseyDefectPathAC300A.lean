module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac300A : Front :=
  Front.close (Cert.unary 0 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 1 12 <| Cert.prune 6 12 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 2 12 <| Cert.prune 9 12 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 0 12 <| Cert.prune 7 12 <| Cert.prune 9 8 <| Cert.prune 2 8 <| Cert.prune 7 0 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune 1 8 <| Cert.prune 9 8 <| Cert.prune 0 8 <| Cert.prune 7 1 <| Cert.prune 2 1 <| Cert.prune 11 8 <| Cert.prune 6 1 <| Cert.branch 0 [
Cert.prune 6 0 <| Cert.prune 3 6 <| Cert.prune 7 0 <| Cert.prune 9 0 <| Cert.prune 4 0 <| Cert.prune 7 3 <| Cert.prune 2 6 <| Cert.prune 9 3 <| Cert.prune 5 3 <| Cert.prune3 6 0 12 <| Cert.empty 6,
Cert.prune 7 0 <| Cert.prune 9 0 <| Cert.prune 6 0 <| Cert.prune 4 7 <| Cert.prune3 7 0 12 <| Cert.empty 7,
Cert.prune 9 0 <| Cert.prune 7 0 <| Cert.prune 4 0 <| Cert.prune 6 0 <| Cert.prune 1 9 <| Cert.prune 2 1 <| Cert.prune 2 9 <| Cert.prune3 9 0 8 <| Cert.prune 5 9 <| Cert.prune 4 9 <| Cert.prune 6 9 <| Cert.prune 3 9 <| Cert.prune3 11 0 8 <| Cert.prune3 11 8 9 <| Cert.prune 3 11 <| Cert.prune 10 3 <| Cert.prune 5 3 <| Cert.prune3 1 0 8 <| Cert.prune 2 1 <| Cert.prune 10 1 <| Cert.prune 11 2 <| Cert.prune 4 11 <| Cert.prune 10 2 <| Cert.prune 6 4 <| Cert.prune3 2 8 11 <| Cert.empty 2],
Cert.prune 2 8 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 9 8 <| Cert.prune 0 8 <| Cert.prune 7 1 <| Cert.prune 11 8 <| Cert.prune 6 1 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 9 3 <| Cert.branch 0 [
Cert.prune 6 0 <| Cert.prune 2 6 <| Cert.prune 9 0 <| Cert.prune 7 0 <| Cert.prune 3 6 <| Cert.prune 4 0 <| Cert.prune 4 9 <| Cert.prune3 6 0 12 <| Cert.empty 6,
Cert.prune 7 0 <| Cert.prune 9 0 <| Cert.prune 6 0 <| Cert.prune 4 9 <| Cert.prune 4 7 <| Cert.prune3 7 0 12 <| Cert.empty 7,
Cert.prune 9 0 <| Cert.prune 7 0 <| Cert.prune 4 0 <| Cert.prune 6 0 <| Cert.prune 3 9 <| Cert.prune 1 9 <| Cert.prune3 9 0 8 <| Cert.prune 5 9 <| Cert.prune 2 9 <| Cert.prune 4 9 <| Cert.prune 6 9 <| Cert.prune3 11 0 8 <| Cert.prune3 11 8 9 <| Cert.prune 2 11 <| Cert.prune 5 11 <| Cert.prune3 6 0 9 <| Cert.branch 1 [
Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.branch 11 [
Cert.prune 3 11 <| Cert.prune 4 11 <| Cert.prune 6 4 <| Cert.prune 5 6 <| Cert.prune 10 3 <| Cert.prune3 3 8 11 <| Cert.empty 3,
Cert.prune 4 11 <| Cert.prune 3 11 <| Cert.prune 10 4 <| Cert.prune3 4 0 11 <| Cert.empty 4],
Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune 4 11 <| Cert.prune 3 11 <| Cert.prune 6 4 <| Cert.prune 5 6 <| Cert.prune3 2 1 11 <| Cert.empty 2]],
Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 9 8 <| Cert.prune 1 8 <| Cert.prune 0 8 <| Cert.prune 11 8 <| Cert.branch 0 [
Cert.prune 6 0 <| Cert.prune 9 0 <| Cert.prune 7 0 <| Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 4 0 <| Cert.prune 1 6 <| Cert.prune 2 3 <| Cert.prune 3 2 <| Cert.prune3 6 0 12 <| Cert.empty 6,
Cert.prune 7 0 <| Cert.prune 9 0 <| Cert.prune 6 0 <| Cert.prune 4 7 <| Cert.prune 1 7 <| Cert.prune3 7 0 12 <| Cert.empty 7,
Cert.prune 9 0 <| Cert.prune 7 0 <| Cert.prune 4 0 <| Cert.prune 6 0 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune3 9 0 8 <| Cert.prune 1 9 <| Cert.prune 5 9 <| Cert.prune 7 1 <| Cert.prune 4 9 <| Cert.prune 6 1 <| Cert.prune3 11 0 8 <| Cert.prune3 11 8 9 <| Cert.prune 1 11 <| Cert.prune 10 1 <| Cert.prune 5 11 <| Cert.prune3 2 1 8 <| Cert.prune 3 2 <| Cert.prune3 6 0 9 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 4 6 <| Cert.prune 7 4 <| Cert.prune 11 4 <| Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune 2 3 <| Cert.empty 2,
Cert.prune 7 5 <| Cert.prune 6 5 <| Cert.prune 4 7 <| Cert.prune 10 5 <| Cert.prune 6 4 <| Cert.branch 4 [
Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 2 <| Cert.prune 10 7 <| Cert.prune 2 10 <| Cert.prune 3 2 <| Cert.prune 11 2 <| Cert.prune3 7 3 5 <| Cert.empty 7,
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 2 <| Cert.prune 10 7 <| Cert.prune 2 10 <| Cert.prune 3 2 <| Cert.prune 11 2 <| Cert.prune3 11 1 2 <| Cert.empty 11],
Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 2 3 <| Cert.empty 2],
Cert.prune 10 5 <| Cert.prune 7 10 <| Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 6 5 <| Cert.prune 11 3 <| Cert.prune 4 11 <| Cert.prune 4 10 <| Cert.prune 7 4 <| Cert.prune 2 7 <| Cert.prune 3 2 <| Cert.prune 6 3 <| Cert.prune3 10 3 5 <| Cert.empty 10]],
Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 9 8 <| Cert.prune 0 8 <| Cert.prune 11 8 <| Cert.prune 3 2 <| Cert.prune 10 2 <| Cert.prune 9 0 <| Cert.prune 7 1 <| Cert.prune 1 2 <| Cert.prune 11 1 <| Cert.prune 9 1 <| Cert.prune 6 1 <| Cert.prune 3 11 <| Cert.prune 9 3 <| Cert.prune 4 0 <| Cert.prune 10 1 <| Cert.prune 10 3 <| Cert.prune 7 10 <| Cert.prune 6 0 <| Cert.prune 6 3 <| Cert.prune3 2 1 8 <| Cert.empty 2])

theorem verified300A : pass twelve[3] survivor3Rows
    (allowed twelve[3] sideB[0] sideC[0]) ac300A = true := by decide +kernel

#print axioms verified300A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
