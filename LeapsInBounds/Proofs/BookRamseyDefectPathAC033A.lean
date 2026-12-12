module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac033A : Front :=
  Front.close (Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 2 12 <| Cert.prune 8 12 <| Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 0 12 <| Cert.prune 1 12 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 2 9 <| Cert.prune 8 3 <| Cert.prune 0 6 <| Cert.prune 6 0 <| Cert.prune 1 6 <| Cert.prune 6 1 <| Cert.prune 7 0 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 7 1 <| Cert.branch 3 [
Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune 6 3 <| Cert.prune 6 8 <| Cert.empty 6,
Cert.prune 8 3 <| Cert.prune 6 3 <| Cert.prune 7 3 <| Cert.prune 9 3 <| Cert.prune 6 7 <| Cert.prune 2 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 0 6 <| Cert.prune 0 7 <| Cert.prune 1 6 <| Cert.prune 1 7 <| Cert.prune 8 2 <| Cert.prune 4 3 <| Cert.prune 5 3 <| Cert.branch 6 [
Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune 5 7 <| Cert.prune3 8 6 7 <| Cert.empty 8,
Cert.prune 5 6 <| Cert.prune 4 6 <| Cert.prune 7 6 <| Cert.prune 4 7 <| Cert.prune3 8 6 7 <| Cert.empty 8],
Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune 7 3 <| Cert.prune 9 3 <| Cert.prune 4 3 <| Cert.prune 5 3 <| Cert.prune 6 8 <| Cert.prune 2 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 8 6 <| Cert.branch 6 [
Cert.prune 4 6 <| Cert.prune 8 6 <| Cert.prune 5 6 <| Cert.prune 5 8 <| Cert.prune3 4 3 6 <| Cert.empty 4,
Cert.prune 5 6 <| Cert.prune 8 6 <| Cert.prune 4 6 <| Cert.prune 4 8 <| Cert.prune3 5 3 6 <| Cert.empty 5],
Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 6 3 <| Cert.prune 9 3 <| Cert.prune 4 3 <| Cert.prune 5 3 <| Cert.prune 7 8 <| Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 8 7 <| Cert.branch 7 [
Cert.prune 4 7 <| Cert.prune 8 7 <| Cert.prune 5 7 <| Cert.prune 5 8 <| Cert.prune3 4 3 7 <| Cert.empty 4,
Cert.prune 5 7 <| Cert.prune 8 7 <| Cert.prune 4 7 <| Cert.prune 4 8 <| Cert.prune3 5 3 7 <| Cert.empty 5]])

theorem verified033A : pass twelve[0] survivor0Rows
    (allowed twelve[0] sideA[3] sideA[3]) ac033A = true := by decide +kernel

#print axioms verified033A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
