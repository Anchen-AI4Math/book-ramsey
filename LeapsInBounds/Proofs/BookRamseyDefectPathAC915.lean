module
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192

def test9_15 : Cert :=
  Cert.unary 1 <| Cert.unary 3 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 12 <| Cert.prune 5 9 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 0 12 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 4 9 <| Cert.prune 2 9 <| Cert.prune 10 5 <| Cert.prune 4 10 <| Cert.prune 11 5 <| Cert.prune 4 11 <| Cert.prune 0 6 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 0 7 <| Cert.branch 4 [
    Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 8 4 <| Cert.prune 0 6 <| Cert.prune3 6 4 12 <| Cert.empty 6,
    Cert.prune 7 4 <| Cert.prune 6 4 <| Cert.prune 8 4 <| Cert.prune 0 7 <| Cert.prune3 7 4 12 <| Cert.empty 7,
    Cert.prune 8 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 5 8 <| Cert.prune 0 8 <| Cert.prune 1 8 <| Cert.branch 8 [
    Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 6 8 <| Cert.prune 7 8 <| Cert.prune3 6 8 12 <| Cert.prune 7 6 <| Cert.prune 3 7 <| Cert.prune 9 3 <| Cert.prune 1 3 <| Cert.prune 0 6 <| Cert.prune 2 6 <| Cert.prune3 7 8 12 <| Cert.empty 7,
    Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 6 8 <| Cert.prune 7 8 <| Cert.prune3 6 8 12 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 0 6 <| Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune 1 3 <| Cert.prune 9 1 <| Cert.prune 0 9 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.prune 2 9 <| Cert.prune 7 0 <| Cert.prune 5 7 <| Cert.prune 0 2 <| Cert.prune 7 0 <| Cert.prune3 7 8 12 <| Cert.empty 7,
    Cert.prune 2 8 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 6 8 <| Cert.prune 7 8 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune3 6 8 12 <| Cert.prune 2 6 <| Cert.prune 7 6 <| Cert.prune 1 7 <| Cert.prune 9 1 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 3 6 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.prune 0 6 <| Cert.prune 6 0 <| Cert.prune 2 0 <| Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.prune 6 3 <| Cert.prune 5 6 <| Cert.prune 7 0 <| Cert.prune 5 7 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune 2 10 <| Cert.prune 2 11 <| Cert.prune 7 2 <| Cert.prune3 1 2 9 <| Cert.empty 1]]

theorem ok9_15 :
    check twelve[9] (allowed twelve[9] sideF[1] sideC[5]) test9_15 = true := by
  decide +kernel

#print axioms ok9_15
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
