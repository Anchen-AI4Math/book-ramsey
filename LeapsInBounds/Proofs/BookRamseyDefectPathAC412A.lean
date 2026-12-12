module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac412A : Front :=
  Front.close (Cert.unary 2 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.empty 2)

theorem verified412A : pass twelve[4] survivor4Rows
    (allowed twelve[4] sideC[1] sideC[2]) ac412A = true := by decide +kernel

#print axioms verified412A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
