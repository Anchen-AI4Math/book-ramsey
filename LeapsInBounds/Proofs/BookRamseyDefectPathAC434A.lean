module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac434A : Front :=
  Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 0 12 <| Cert.prune 1 12 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 9 8 <| Cert.prune 0 6 <| Cert.prune 0 7 <| Cert.prune 1 6 <| Cert.prune 1 7 <| Cert.prune 6 7 <| Cert.prune 7 6 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.branch 2 [
Cert.prune 9 2 <| Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 7 2 <| Cert.prune 6 7 <| Cert.empty 6,
Cert.prune 9 2 <| Cert.prune 8 2 <| Cert.prune 3 8 <| Cert.prune 0 8 <| Cert.prune 1 8 <| Cert.prune 4 2 <| Cert.prune 10 8 <| Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 7 2 <| Cert.prune 6 7 <| Cert.empty 6,
Cert.prune 9 2 <| Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 7 2 <| Cert.prune 3 7 <| Cert.prune 8 2 <| Cert.prune 0 2 <| Cert.prune 4 2 <| Cert.branch 6 [
Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 4 7 <| Cert.prune 9 4 <| Cert.prune 5 7 <| Cert.prune 5 9 <| Cert.prune 3 5 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune3 4 2 6 <| Cert.empty 4,
Cert.prune 5 6 <| Cert.prune 4 6 <| Cert.prune 7 6 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune3 12 6 7 <| Cert.empty 12],
Cert.prune 9 2 <| Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 7 2 <| Cert.prune 3 7 <| Cert.prune 8 2 <| Cert.prune 0 2 <| Cert.prune 4 2 <| Cert.branch 6 [
Cert.prune 5 6 <| Cert.prune 4 6 <| Cert.prune 7 6 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune3 12 6 7 <| Cert.empty 12,
Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 4 7 <| Cert.prune 9 4 <| Cert.prune 5 9 <| Cert.prune 3 5 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune3 4 2 7 <| Cert.empty 4]])

theorem verified434A : pass twelve[4] survivor4Rows
    (allowed twelve[4] sideC[3] sideC[4]) ac434A = true := by decide +kernel

#print axioms verified434A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
