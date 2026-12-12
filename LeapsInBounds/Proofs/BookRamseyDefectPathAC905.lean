module
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192

def test9_05 : Cert :=
  Cert.unary 1 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 12 <| Cert.prune 5 9 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune 3 1 <| Cert.prune 0 12 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 4 9 <| Cert.prune 8 1 <| Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune 4 10 <| Cert.prune 4 11 <| Cert.prune 0 6 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 0 7 <| Cert.prune 9 3 <| Cert.prune 0 9 <| Cert.prune 2 0 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 9 2 <| Cert.prune 1 9 <| Cert.branch 9 [
    Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.prune 0 2 <| Cert.prune 8 0 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.branch 0 [
    Cert.prune 10 0 <| Cert.prune 2 0 <| Cert.prune 11 0 <| Cert.prune 11 2 <| Cert.prune3 2 0 9 <| Cert.empty 2,
    Cert.prune 11 0 <| Cert.prune 2 0 <| Cert.prune 10 0 <| Cert.prune 10 2 <| Cert.prune3 2 0 9 <| Cert.empty 2],
    Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.prune 2 3 <| Cert.branch 1 [
    Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 3 1 <| Cert.prune 5 1 <| Cert.prune 6 7 <| Cert.prune 2 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 3 2 <| Cert.empty 3,
    Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 3 1 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 7 1 <| Cert.prune 2 7 <| Cert.prune 5 1 <| Cert.prune 6 3 <| Cert.prune 0 3 <| Cert.prune 2 3 <| Cert.prune 0 6 <| Cert.prune3 10 1 9 <| Cert.prune3 11 1 9 <| Cert.branch 3 [
    Cert.prune 10 3 <| Cert.prune 5 10 <| Cert.prune 2 10 <| Cert.prune 0 10 <| Cert.prune 2 3 <| Cert.prune 11 3 <| Cert.prune 7 2 <| Cert.prune3 11 9 10 <| Cert.empty 11,
    Cert.prune 11 3 <| Cert.prune 5 11 <| Cert.prune 2 11 <| Cert.prune 0 11 <| Cert.prune 2 3 <| Cert.prune 10 3 <| Cert.prune 7 2 <| Cert.prune3 10 9 11 <| Cert.empty 10],
    Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 3 1 <| Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune 6 1 <| Cert.prune 2 6 <| Cert.prune 5 1 <| Cert.prune 7 3 <| Cert.prune 0 3 <| Cert.prune 2 3 <| Cert.prune 0 7 <| Cert.prune3 10 1 9 <| Cert.prune3 11 1 9 <| Cert.branch 3 [
    Cert.prune 10 3 <| Cert.prune 5 10 <| Cert.prune 2 10 <| Cert.prune 0 10 <| Cert.prune 2 3 <| Cert.prune 11 3 <| Cert.prune 6 2 <| Cert.prune3 11 9 10 <| Cert.empty 11,
    Cert.prune 11 3 <| Cert.prune 5 11 <| Cert.prune 2 11 <| Cert.prune 0 11 <| Cert.prune 2 3 <| Cert.prune 10 3 <| Cert.prune 6 2 <| Cert.prune3 10 9 11 <| Cert.empty 10]]]

theorem ok9_05 :
    check twelve[9] (allowed twelve[9] sideF[0] sideC[5]) test9_05 = true := by
  decide +kernel

#print axioms ok9_05
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
