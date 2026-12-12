module
public import LeapsInBounds.Proofs.BookRamseyDefectPathFront

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def test7_5 : Front :=
  Front.close (Cert.unary 0 <| Cert.unary 3 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 12 <| Cert.prune 5 9 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 0 12 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 4 9 <| Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune 10 5 <| Cert.prune 4 10 <| Cert.prune 11 5 <| Cert.prune 4 11 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 8 4 <| Cert.prune 0 6 <| Cert.prune3 6 4 12 <| Cert.empty 6,
Cert.prune 7 4 <| Cert.prune 6 4 <| Cert.prune 8 4 <| Cert.prune 0 7 <| Cert.prune3 7 4 12 <| Cert.empty 7,
Cert.prune 8 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 0 8 <| Cert.prune 5 8 <| Cert.prune 2 8 <| Cert.prune3 0 4 12 <| Cert.prune 9 0 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.branch 8 [
Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune 6 8 <| Cert.prune 7 8 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune3 6 8 12 <| Cert.prune 7 6 <| Cert.prune 3 7 <| Cert.prune 2 6 <| Cert.prune 9 3 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.prune 1 6 <| Cert.prune3 7 8 12 <| Cert.empty 7,
Cert.prune 2 8 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 6 8 <| Cert.prune 7 8 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune3 6 8 12 <| Cert.prune 1 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 3 6 <| Cert.prune3 7 8 12 <| Cert.empty 7,
Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 6 8 <| Cert.prune 7 8 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune3 6 8 12 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 7 6 <| Cert.prune 1 7 <| Cert.prune 0 6 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 2 3 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.prune 9 2 <| Cert.prune 10 9 <| Cert.prune 11 9 <| Cert.prune 1 9 <| Cert.prune3 7 8 12 <| Cert.empty 7]])

theorem ok7_5 : pass twelve[7] [[4866, 2245, 3338, 1636, 4352, 648, 4362, 5154, 597, 2345, 140, 518, 209], [4866, 3141, 2442, 740, 4352, 1544, 4362, 5132, 597, 2345, 162, 518, 209], [4866, 3141, 2442, 1636, 4352, 648, 4362, 5156, 597, 2345, 138, 518, 209], [5634, 901, 3146, 2468, 4352, 584, 4388, 5130, 602, 2339, 133, 524, 209], [4866, 2245, 3338, 1636, 4608, 392, 4362, 5154, 613, 2329, 140, 518, 209], [4866, 3141, 2442, 740, 4608, 1288, 4362, 5132, 613, 2329, 162, 518, 209]]
    (allowed twelve[7] sideE[0] sideC[5]) test7_5 = true := by decide +kernel

#print axioms ok7_5
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
