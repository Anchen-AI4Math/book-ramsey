module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac344A : Front :=
  Front.close (Cert.unary 0 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 2 12 <| Cert.prune 1 12 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 0 6 <| Cert.prune 9 8 <| Cert.prune 0 7 <| Cert.prune 1 6 <| Cert.prune 1 7 <| Cert.prune 2 8 <| Cert.prune 6 7 <| Cert.prune 7 6 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.branch 3 [
Cert.prune 9 3 <| Cert.prune 6 3 <| Cert.prune 2 6 <| Cert.prune 7 3 <| Cert.prune 6 7 <| Cert.empty 6,
Cert.prune 9 3 <| Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune 11 2 <| Cert.prune 1 8 <| Cert.prune 4 3 <| Cert.prune 5 3 <| Cert.prune 10 8 <| Cert.prune 6 3 <| Cert.prune 7 3 <| Cert.prune 6 7 <| Cert.empty 6,
Cert.prune 9 3 <| Cert.prune 6 3 <| Cert.prune 2 6 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.prune 8 3 <| Cert.prune 4 3 <| Cert.prune 5 3 <| Cert.branch 6 [
Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 9 4 <| Cert.prune 7 6 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune 5 9 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune3 9 3 5 <| Cert.empty 9,
Cert.prune 5 6 <| Cert.prune 4 6 <| Cert.prune 9 5 <| Cert.prune 7 6 <| Cert.prune 5 7 <| Cert.prune 4 7 <| Cert.prune 4 9 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune3 9 3 4 <| Cert.empty 9],
Cert.prune 9 3 <| Cert.prune 6 3 <| Cert.prune 2 6 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 4 3 <| Cert.prune 5 3 <| Cert.branch 6 [
Cert.prune 5 6 <| Cert.prune 4 6 <| Cert.prune 7 6 <| Cert.prune 5 7 <| Cert.prune 9 5 <| Cert.prune 4 9 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune3 9 3 4 <| Cert.empty 9,
Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 4 7 <| Cert.prune 9 4 <| Cert.prune 5 9 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune3 9 3 5 <| Cert.empty 9]])

theorem verified344A : pass twelve[3] survivor3Rows
    (allowed twelve[3] sideB[4] sideC[4]) ac344A = true := by decide +kernel

#print axioms verified344A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
