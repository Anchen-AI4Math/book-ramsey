module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac404A : Front :=
  Front.close (Cert.unary 1 <| Cert.unary 2 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 0 12 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 3 12 <| Cert.prune 1 6 <| Cert.prune 9 8 <| Cert.prune 1 7 <| Cert.prune 3 2 <| Cert.prune 0 6 <| Cert.prune 0 7 <| Cert.prune 3 8 <| Cert.prune 6 7 <| Cert.prune 7 6 <| Cert.prune 4 11 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 5 11 <| Cert.branch 2 [
Cert.prune 9 2 <| Cert.prune 3 2 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 6 7 <| Cert.empty 6,
Cert.prune 9 2 <| Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune 0 8 <| Cert.prune 5 2 <| Cert.prune 10 8 <| Cert.prune 3 8 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 6 7 <| Cert.empty 6,
Cert.prune 9 2 <| Cert.prune 3 2 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 3 6 <| Cert.prune 3 7 <| Cert.prune 8 2 <| Cert.prune 5 2 <| Cert.branch 6 [
Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune3 12 6 7 <| Cert.empty 12,
Cert.prune 5 6 <| Cert.prune 4 6 <| Cert.prune 7 6 <| Cert.prune 5 7 <| Cert.prune 9 5 <| Cert.prune 4 7 <| Cert.prune 4 9 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune3 5 2 6 <| Cert.empty 5],
Cert.prune 9 2 <| Cert.prune 3 2 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 3 6 <| Cert.prune 3 7 <| Cert.prune 8 2 <| Cert.prune 5 2 <| Cert.branch 6 [
Cert.prune 5 6 <| Cert.prune 4 6 <| Cert.prune 7 6 <| Cert.prune 5 7 <| Cert.prune 9 5 <| Cert.prune 4 9 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune3 5 2 7 <| Cert.empty 5,
Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune3 12 6 7 <| Cert.empty 12]])

theorem verified404A : pass twelve[4] survivor4Rows
    (allowed twelve[4] sideC[0] sideC[4]) ac404A = true := by decide +kernel

#print axioms verified404A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
