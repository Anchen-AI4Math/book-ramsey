module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac222RRR : Front :=
  Front.close (Cert.unary 0 <| Cert.unary 2 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 6 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 1 12 <| Cert.prune 7 12 <| Cert.prune 0 12 <| Cert.prune 6 12 <| Cert.prune 4 10 <| Cert.prune 10 4 <| Cert.prune 5 10 <| Cert.prune 10 5 <| Cert.prune 11 4 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 11 5 <| Cert.branch 0 [
Cert.prune 6 0 <| Cert.prune 9 0 <| Cert.prune 8 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 2 6 <| Cert.prune 7 0 <| Cert.prune 1 6 <| Cert.prune3 6 0 12 <| Cert.empty 6,
Cert.prune 9 0 <| Cert.prune 7 0 <| Cert.prune 8 0 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 6 0 <| Cert.prune 1 7 <| Cert.prune 2 8 <| Cert.prune3 7 0 12 <| Cert.empty 7,
Cert.prune 6 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 2 0 <| Cert.prune 7 0 <| Cert.prune 1 6 <| Cert.prune 2 9 <| Cert.prune3 6 0 12 <| Cert.empty 6,
Cert.prune 8 0 <| Cert.prune 7 0 <| Cert.prune 9 0 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 6 0 <| Cert.prune 1 7 <| Cert.prune3 7 0 12 <| Cert.empty 7,
Cert.prune 6 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 2 0 <| Cert.prune 7 0 <| Cert.prune 4 0 <| Cert.prune 1 6 <| Cert.prune3 6 0 12 <| Cert.empty 6,
Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 7 0 <| Cert.prune 10 0 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 11 0 <| Cert.prune 6 0 <| Cert.prune 1 7 <| Cert.prune 4 0 <| Cert.prune3 7 0 12 <| Cert.empty 7,
Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 8 0 <| Cert.prune 11 0 <| Cert.prune 6 0 <| Cert.prune 2 0 <| Cert.prune 7 0 <| Cert.prune3 2 0 12 <| Cert.branch 10 [
Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune 8 10 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 2 10 <| Cert.prune 1 8 <| Cert.prune3 8 0 10 <| Cert.empty 8,
Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune 8 10 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 11 2 <| Cert.prune 9 2 <| Cert.prune3 8 0 10 <| Cert.empty 8,
Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune 8 10 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 2 10 <| Cert.prune 3 8 <| Cert.prune 11 3 <| Cert.prune3 8 0 10 <| Cert.empty 8,
Cert.prune 4 10 <| Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune 8 10 <| Cert.prune 5 10 <| Cert.prune 2 10 <| Cert.prune 11 4 <| Cert.prune3 8 0 10 <| Cert.empty 8,
Cert.prune 5 10 <| Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune 8 10 <| Cert.prune 4 10 <| Cert.prune 2 10 <| Cert.prune 11 5 <| Cert.prune3 8 0 10 <| Cert.empty 8],
Cert.prune 6 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 11 0 <| Cert.prune 10 0 <| Cert.prune 2 0 <| Cert.prune 7 0 <| Cert.prune 4 0 <| Cert.prune 1 6 <| Cert.prune3 6 0 12 <| Cert.empty 6,
Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 7 0 <| Cert.prune 11 0 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 10 0 <| Cert.prune 6 0 <| Cert.prune 1 7 <| Cert.prune 4 0 <| Cert.prune3 7 0 12 <| Cert.empty 7,
Cert.prune 8 0 <| Cert.prune 11 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 6 0 <| Cert.prune 2 0 <| Cert.prune 7 0 <| Cert.prune3 2 0 12 <| Cert.branch 11 [
Cert.prune 3 11 <| Cert.prune 1 11 <| Cert.prune 9 11 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 2 11 <| Cert.prune 1 9 <| Cert.prune3 9 0 11 <| Cert.empty 9,
Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune 1 11 <| Cert.prune 9 11 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 10 2 <| Cert.prune 8 2 <| Cert.prune3 9 0 11 <| Cert.empty 9,
Cert.prune 3 11 <| Cert.prune 1 11 <| Cert.prune 9 11 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 2 11 <| Cert.prune 3 9 <| Cert.prune 10 3 <| Cert.prune3 9 0 11 <| Cert.empty 9,
Cert.prune 4 11 <| Cert.prune 3 11 <| Cert.prune 1 11 <| Cert.prune 9 11 <| Cert.prune 5 11 <| Cert.prune 2 11 <| Cert.prune 10 4 <| Cert.prune3 9 0 11 <| Cert.empty 9,
Cert.prune 5 11 <| Cert.prune 3 11 <| Cert.prune 1 11 <| Cert.prune 9 11 <| Cert.prune 4 11 <| Cert.prune 2 11 <| Cert.prune 10 5 <| Cert.prune3 9 0 11 <| Cert.empty 9]])

theorem verified222RRR : pass twelve[2] survivor2Rows
    (dropRow (dropRow (dropRow (allowed twelve[2] sideB[2] sideB[2]) 0 5636) 0 6404) 0 4868) ac222RRR = true := by decide +kernel

#print axioms verified222RRR
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
