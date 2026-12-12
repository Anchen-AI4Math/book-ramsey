module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac330A : Front :=
  Front.close (Cert.unary 0 <| Cert.unary 2 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 1 12 <| Cert.prune 0 12 <| Cert.prune 6 12 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 9 12 <| Cert.prune 7 0 <| Cert.prune 7 1 <| Cert.prune 9 8 <| Cert.prune 6 0 <| Cert.prune 6 1 <| Cert.prune 10 4 <| Cert.prune 10 5 <| Cert.prune 11 4 <| Cert.prune 11 5 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune 9 8 <| Cert.prune 1 8 <| Cert.prune 11 8 <| Cert.prune 0 1 <| Cert.prune 0 8 <| Cert.empty 0,
Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 9 8 <| Cert.prune 1 8 <| Cert.prune 11 8 <| Cert.prune 0 1 <| Cert.prune 0 8 <| Cert.empty 0,
Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 9 8 <| Cert.prune 11 8 <| Cert.prune 0 8 <| Cert.prune 1 8 <| Cert.branch 0 [
Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 10 1 <| Cert.prune 9 1 <| Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 11 1 <| Cert.prune 6 9 <| Cert.prune 2 3 <| Cert.prune 3 2 <| Cert.prune3 12 0 1 <| Cert.empty 12,
Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 9 0 <| Cert.prune 1 0 <| Cert.prune 11 1 <| Cert.prune 9 1 <| Cert.prune 10 1 <| Cert.prune3 12 0 1 <| Cert.empty 12,
Cert.prune 11 0 <| Cert.prune 10 0 <| Cert.prune 9 0 <| Cert.prune 1 0 <| Cert.prune 10 1 <| Cert.prune 9 1 <| Cert.prune 11 1 <| Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune3 11 0 8 <| Cert.empty 11],
Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 9 8 <| Cert.prune 0 8 <| Cert.prune 1 8 <| Cert.prune 11 8 <| Cert.prune 9 0 <| Cert.prune 9 1 <| Cert.branch 0 [
Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 11 1 <| Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune 10 1 <| Cert.prune3 11 1 8 <| Cert.empty 11,
Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune3 12 0 1 <| Cert.empty 12]])

theorem verified330A : pass twelve[3] survivor3Rows
    (allowed twelve[3] sideB[3] sideC[0]) ac330A = true := by decide +kernel

#print axioms verified330A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
