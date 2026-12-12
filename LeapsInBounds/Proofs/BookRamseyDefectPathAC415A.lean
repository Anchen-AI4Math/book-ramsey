module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac415A : Front :=
  Front.close (Cert.unary 2 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.empty 2)

theorem verified415A : pass twelve[4] survivor4Rows
    (allowed twelve[4] sideC[1] sideC[5]) ac415A = true := by decide +kernel

#print axioms verified415A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
