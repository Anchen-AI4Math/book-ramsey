module
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192

def test9_24 : Cert :=
  Cert.unary 1 <| Cert.unary 3 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 6 7 <| Cert.empty 6

theorem ok9_24 :
    check twelve[9] (allowed twelve[9] sideF[2] sideC[4]) test9_24 = true := by
  decide +kernel

#print axioms ok9_24
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
