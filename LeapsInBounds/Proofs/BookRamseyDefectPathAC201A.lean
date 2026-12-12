module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac201A : Front :=
  Front.close (Cert.unary 0 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 6 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 1 12 <| Cert.prune 2 12 <| Cert.prune 8 12 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 0 12 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 4 10 <| Cert.prune 4 11 <| Cert.prune 5 10 <| Cert.prune 5 11 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.branch 0 [
Cert.prune 6 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 4 0 <| Cert.prune 5 6 <| Cert.prune 7 0 <| Cert.prune 4 6 <| Cert.prune 1 6 <| Cert.prune 8 6 <| Cert.prune 2 8 <| Cert.prune 2 9 <| Cert.prune3 6 0 12 <| Cert.empty 6,
Cert.prune 8 0 <| Cert.prune 7 0 <| Cert.prune 9 0 <| Cert.prune 4 0 <| Cert.prune 6 0 <| Cert.prune 4 7 <| Cert.prune 1 7 <| Cert.prune 2 9 <| Cert.prune 2 8 <| Cert.prune3 7 0 12 <| Cert.empty 7,
Cert.prune 6 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 4 0 <| Cert.prune 7 0 <| Cert.prune 4 6 <| Cert.prune 1 6 <| Cert.prune3 6 0 12 <| Cert.empty 6,
Cert.prune 7 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 4 0 <| Cert.prune 6 0 <| Cert.prune 4 7 <| Cert.prune 1 7 <| Cert.prune3 7 0 12 <| Cert.empty 7,
Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 4 0 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 2 8 <| Cert.prune3 6 0 12 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 8 4 <| Cert.prune 5 6 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 9 4 <| Cert.prune 5 7 <| Cert.prune 1 6 <| Cert.prune 9 8 <| Cert.prune 2 9 <| Cert.prune 3 8 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 8 2 <| Cert.prune 5 8 <| Cert.prune 9 8 <| Cert.prune 5 9 <| Cert.prune3 7 0 6 <| Cert.empty 7,
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 6 <| Cert.prune 3 7 <| Cert.prune3 7 0 6 <| Cert.empty 7],
Cert.prune 6 4 <| Cert.prune 8 4 <| Cert.prune 5 6 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 7 4 <| Cert.prune 9 4 <| Cert.prune 1 6 <| Cert.prune3 8 0 4 <| Cert.empty 8,
Cert.prune 7 4 <| Cert.prune 8 4 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 9 4 <| Cert.prune 6 4 <| Cert.prune 5 7 <| Cert.prune3 8 0 4 <| Cert.empty 8,
Cert.prune 6 4 <| Cert.prune 9 4 <| Cert.prune 8 4 <| Cert.prune 5 6 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 7 4 <| Cert.prune 5 9 <| Cert.prune 1 6 <| Cert.prune 3 8 <| Cert.prune3 9 0 4 <| Cert.empty 9,
Cert.prune 7 4 <| Cert.prune 9 4 <| Cert.prune 8 4 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 6 4 <| Cert.prune 5 7 <| Cert.prune 5 9 <| Cert.prune 3 8 <| Cert.prune3 9 0 4 <| Cert.empty 9,
Cert.prune 6 4 <| Cert.prune 10 4 <| Cert.prune 8 4 <| Cert.prune 5 6 <| Cert.prune 11 4 <| Cert.prune 7 4 <| Cert.prune 9 4 <| Cert.prune 1 6 <| Cert.prune 5 10 <| Cert.prune 9 8 <| Cert.prune 2 9 <| Cert.prune 3 8 <| Cert.prune3 6 0 4 <| Cert.empty 6,
Cert.prune 6 4 <| Cert.prune 11 4 <| Cert.prune 8 4 <| Cert.prune 5 6 <| Cert.prune 10 4 <| Cert.prune 7 4 <| Cert.prune 9 4 <| Cert.prune 1 6 <| Cert.prune 5 11 <| Cert.prune 9 8 <| Cert.prune 2 9 <| Cert.prune 3 8 <| Cert.prune3 11 0 4 <| Cert.empty 11,
Cert.prune 7 4 <| Cert.prune 11 4 <| Cert.prune 8 4 <| Cert.prune 10 4 <| Cert.prune 9 4 <| Cert.prune 6 4 <| Cert.prune 5 7 <| Cert.prune 5 11 <| Cert.prune 9 8 <| Cert.prune 2 9 <| Cert.prune 3 8 <| Cert.prune3 11 0 4 <| Cert.empty 11]])

theorem verified201A : pass twelve[2] survivor2Rows
    (allowed twelve[2] sideB[0] sideB[1]) ac201A = true := by decide +kernel

#print axioms verified201A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
