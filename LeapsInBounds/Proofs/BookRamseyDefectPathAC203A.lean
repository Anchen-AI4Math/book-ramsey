module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac203A : Front :=
  Front.close (Cert.unary 0 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 6 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 7 12 <| Cert.prune 6 12 <| Cert.prune 1 12 <| Cert.prune 2 12 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 0 6 <| Cert.prune 0 7 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 4 0 <| Cert.prune 1 6 <| Cert.prune 1 7 <| Cert.prune 5 10 <| Cert.prune 5 11 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 3 7 <| Cert.prune 5 7 <| Cert.prune 2 7 <| Cert.prune 2 3 <| Cert.prune3 12 6 7 <| Cert.empty 12,
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune3 12 6 7 <| Cert.empty 12,
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 4 7 <| Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 5 7 <| Cert.prune3 12 6 7 <| Cert.empty 12,
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 4 6 <| Cert.prune 7 6 <| Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 5 7 <| Cert.prune3 12 6 7 <| Cert.empty 12,
Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 4 6 <| Cert.prune 7 6 <| Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 5 7 <| Cert.prune3 12 6 7 <| Cert.empty 12])

theorem verified203A : pass twelve[2] survivor2Rows
    (allowed twelve[2] sideB[0] sideB[3]) ac203A = true := by decide +kernel

#print axioms verified203A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
