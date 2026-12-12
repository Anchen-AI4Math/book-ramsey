module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac304A : Front :=
  Front.close (Cert.unary 0 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 1 12 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 2 12 <| Cert.prune 9 8 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 0 6 <| Cert.prune 0 7 <| Cert.prune 9 0 <| Cert.prune 4 0 <| Cert.prune 8 0 <| Cert.prune 1 6 <| Cert.prune 1 7 <| Cert.prune 2 8 <| Cert.prune 6 7 <| Cert.prune 7 6 <| Cert.prune 5 11 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune 9 8 <| Cert.prune 1 8 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 10 8 <| Cert.prune 1 9 <| Cert.prune 2 1 <| Cert.prune3 9 0 8 <| Cert.empty 9,
Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 9 8 <| Cert.prune 1 8 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 10 8 <| Cert.prune 1 9 <| Cert.prune3 9 0 8 <| Cert.empty 9,
Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 9 8 <| Cert.prune 1 8 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 10 8 <| Cert.prune 1 9 <| Cert.prune3 9 0 8 <| Cert.empty 9])

theorem verified304A : pass twelve[3] survivor3Rows
    (allowed twelve[3] sideB[0] sideC[4]) ac304A = true := by decide +kernel

#print axioms verified304A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
