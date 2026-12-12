module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac023A : Front :=
  Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 0 12 <| Cert.prune 1 12 <| Cert.prune 8 12 <| Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 10 4 <| Cert.prune 10 5 <| Cert.prune 11 4 <| Cert.prune 11 5 <| Cert.branch 9 [
Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune 0 9 <| Cert.prune 1 9 <| Cert.prune 0 1 <| Cert.empty 0,
Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 0 9 <| Cert.prune 1 9 <| Cert.prune 0 1 <| Cert.empty 0,
Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 0 9 <| Cert.prune 1 9 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.branch 0 [
Cert.prune 8 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune3 12 0 1 <| Cert.empty 12,
Cert.prune 10 0 <| Cert.prune 8 0 <| Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 8 1 <| Cert.prune 11 1 <| Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 10 1 <| Cert.prune3 10 0 9 <| Cert.empty 10,
Cert.prune 11 0 <| Cert.prune 8 0 <| Cert.prune 10 0 <| Cert.prune 1 0 <| Cert.prune 8 1 <| Cert.prune 10 1 <| Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune 11 1 <| Cert.prune3 11 0 9 <| Cert.empty 11],
Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 0 9 <| Cert.prune 1 9 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.branch 0 [
Cert.prune 8 0 <| Cert.prune 11 0 <| Cert.prune 10 0 <| Cert.prune 1 0 <| Cert.prune 11 1 <| Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune 10 1 <| Cert.prune3 11 1 9 <| Cert.empty 11,
Cert.prune 8 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 10 1 <| Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 11 1 <| Cert.prune3 10 1 9 <| Cert.empty 10,
Cert.prune 8 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 8 1 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune3 12 0 1 <| Cert.empty 12]])

theorem verified023A : pass twelve[0] survivor0Rows
    (allowed twelve[0] sideA[2] sideA[3]) ac023A = true := by decide +kernel

#print axioms verified023A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
