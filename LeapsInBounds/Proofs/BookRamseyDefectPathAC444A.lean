module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac444A : Front :=
  Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 0 12 <| Cert.prune 1 12 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 3 2 <| Cert.prune 9 8 <| Cert.prune 0 1 <| Cert.prune 1 0 <| Cert.prune 6 7 <| Cert.prune 7 6 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.branch 0 [
Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 8 1 <| Cert.prune 3 8 <| Cert.prune 9 1 <| Cert.prune 2 8 <| Cert.prune 10 1 <| Cert.prune 10 8 <| Cert.prune 3 10 <| Cert.prune 11 1 <| Cert.prune 11 3 <| Cert.prune 9 11 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 2 9 <| Cert.prune 3 2 <| Cert.prune3 10 0 8 <| Cert.empty 10,
Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 8 0 <| Cert.prune 3 8 <| Cert.prune 9 1 <| Cert.prune 2 8 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune 9 3 <| Cert.prune3 12 0 1 <| Cert.empty 12,
Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 8 1 <| Cert.prune 3 8 <| Cert.prune 9 1 <| Cert.prune 2 8 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune 9 3 <| Cert.prune3 12 0 1 <| Cert.empty 12,
Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 8 0 <| Cert.prune 3 8 <| Cert.prune 9 1 <| Cert.prune 2 8 <| Cert.prune 10 1 <| Cert.prune 10 8 <| Cert.prune 3 10 <| Cert.prune 11 3 <| Cert.prune 9 11 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 2 9 <| Cert.prune 3 2 <| Cert.prune3 10 1 8 <| Cert.empty 10])

theorem verified444A : pass twelve[4] survivor4Rows
    (allowed twelve[4] sideC[4] sideC[4]) ac444A = true := by decide +kernel

#print axioms verified444A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
