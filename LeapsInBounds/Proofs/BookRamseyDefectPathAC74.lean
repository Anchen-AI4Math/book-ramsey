module
public import LeapsInBounds.Proofs.BookRamseyDefectPathFront

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def test7_4 : Front :=
  Front.close (Cert.unary 0 <| Cert.unary 3 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 6 7 <| Cert.empty 6)

theorem ok7_4 : pass twelve[7] [[4866, 2245, 3338, 1636, 4352, 648, 4362, 5154, 597, 2345, 140, 518, 209], [4866, 3141, 2442, 740, 4352, 1544, 4362, 5132, 597, 2345, 162, 518, 209], [4866, 3141, 2442, 1636, 4352, 648, 4362, 5156, 597, 2345, 138, 518, 209], [5634, 901, 3146, 2468, 4352, 584, 4388, 5130, 602, 2339, 133, 524, 209], [4866, 2245, 3338, 1636, 4608, 392, 4362, 5154, 613, 2329, 140, 518, 209], [4866, 3141, 2442, 740, 4608, 1288, 4362, 5132, 613, 2329, 162, 518, 209]]
    (allowed twelve[7] sideE[0] sideC[4]) test7_4 = true := by decide +kernel

#print axioms ok7_4
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
