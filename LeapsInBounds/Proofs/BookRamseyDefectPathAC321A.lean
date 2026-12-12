module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac321A : Front :=
  Front.close (Cert.unary 0 <| Cert.unary 2 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 10 <| Cert.unary 11 <| Cert.empty 8)

theorem verified321A : pass twelve[3] survivor3Rows
    (allowed twelve[3] sideB[2] sideC[1]) ac321A = true := by decide +kernel

#print axioms verified321A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
