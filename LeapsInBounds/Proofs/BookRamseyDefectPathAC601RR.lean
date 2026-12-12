module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables68

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac601RR : Front :=
  Front.close (Cert.unary 0 <| Cert.unary 3 <| Cert.unary 5 <| Cert.unary 6 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 0 12 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 4 10 <| Cert.prune 4 11 <| Cert.prune 5 10 <| Cert.prune 5 11 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 5 6 <| Cert.prune 0 6 <| Cert.prune3 6 4 12 <| Cert.empty 6,
Cert.prune 7 4 <| Cert.prune 6 4 <| Cert.prune 5 7 <| Cert.prune 0 7 <| Cert.prune3 7 4 12 <| Cert.empty 7])

theorem verified601RR : pass twelve[6] survivor6Rows
    (dropRow (dropRow (allowed twelve[6] sideE[0] sideB[1]) 4 4352) 4 4608) ac601RR = true := by decide +kernel

#print axioms verified601RR
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
