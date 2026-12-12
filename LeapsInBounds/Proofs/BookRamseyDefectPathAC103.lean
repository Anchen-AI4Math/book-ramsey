module
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192

def test10_3 : Cert :=
  Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 6 7 <| Cert.empty 6

theorem ok10_3 :
    check twelve[10] (allowed twelve[10] sideE[0] sideD[3]) test10_3 = true := by
  decide +kernel

#print axioms ok10_3
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
