module
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192

def test9_01 : Cert :=
  Cert.unary 1 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 10 <| Cert.unary 11 <| Cert.empty 8

theorem ok9_01 :
    check twelve[9] (allowed twelve[9] sideF[0] sideC[1]) test9_01 = true := by
  decide +kernel

#print axioms ok9_01
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
