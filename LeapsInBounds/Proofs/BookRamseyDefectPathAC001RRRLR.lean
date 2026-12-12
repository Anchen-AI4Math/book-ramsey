module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac001RRRLR : Front :=
  Front.close (Cert.unary 1 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 2 0 <| Cert.prune 1 12 <| Cert.prune 4 10 <| Cert.prune 4 11 <| Cert.prune 5 10 <| Cert.prune 5 11 <| Cert.prune3 1 0 12 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune3 2 0 12 <| Cert.branch 1 [
Cert.prune 6 1 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 2 6 <| Cert.prune 9 1 <| Cert.prune 4 6 <| Cert.prune 7 1 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 8 1 <| Cert.prune 8 6 <| Cert.prune 2 3 <| Cert.prune 3 2 <| Cert.prune 9 3 <| Cert.prune 4 9 <| Cert.prune 7 9 <| Cert.prune 5 7 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune 11 4 <| Cert.prune3 8 1 6 <| Cert.empty 8,
Cert.prune 7 1 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 6 1 <| Cert.prune 2 9 <| Cert.prune 8 1 <| Cert.prune 4 1 <| Cert.prune 2 7 <| Cert.prune3 7 1 12 <| Cert.empty 7,
Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 3 8 <| Cert.prune 7 1 <| Cert.prune 2 8 <| Cert.prune 9 1 <| Cert.prune 4 1 <| Cert.prune 2 6 <| Cert.prune3 6 1 12 <| Cert.empty 6,
Cert.prune 7 1 <| Cert.prune 3 7 <| Cert.prune 5 7 <| Cert.prune 2 7 <| Cert.prune 8 1 <| Cert.prune 4 7 <| Cert.prune 6 1 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 9 1 <| Cert.prune 9 7 <| Cert.prune 2 3 <| Cert.prune 3 2 <| Cert.prune 8 3 <| Cert.prune 4 8 <| Cert.prune 6 8 <| Cert.prune 5 6 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune 10 4 <| Cert.prune3 9 1 7 <| Cert.empty 9])

theorem verified001RRRLR : pass twelve[0] survivor0Rows
    (dropRow (put (dropRow (dropRow (dropRow (allowed twelve[0] sideA[0] sideA[1]) 0 4868) 0 5636) 0 6404) 0 [7172]) 1 4880) ac001RRRLR = true := by decide +kernel

#print axioms verified001RRRLR
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
