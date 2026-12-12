module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables68

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac544A : Front :=
  Front.close (Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 2 12 <| Cert.prune 8 12 <| Cert.prune 0 12 <| Cert.prune 1 12 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 5 9 <| Cert.prune 11 3 <| Cert.prune 4 9 <| Cert.prune 11 4 <| Cert.prune 10 3 <| Cert.prune 5 10 <| Cert.prune 3 4 <| Cert.prune 9 3 <| Cert.prune 2 9 <| Cert.prune 8 3 <| Cert.branch 3 [
Cert.prune 6 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 4 3 <| Cert.prune 8 4 <| Cert.prune 5 3 <| Cert.prune 0 6 <| Cert.prune 0 7 <| Cert.prune 1 6 <| Cert.prune 1 7 <| Cert.prune 5 4 <| Cert.prune 6 7 <| Cert.prune 2 6 <| Cert.prune 7 6 <| Cert.prune 2 7 <| Cert.prune 8 2 <| Cert.branch 4 [
Cert.prune 5 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune3 8 4 6 <| Cert.empty 8,
Cert.prune 5 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune3 8 4 7 <| Cert.empty 8],
Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune 7 3 <| Cert.prune 4 3 <| Cert.prune 7 4 <| Cert.prune 5 3 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 5 4 <| Cert.prune 6 8 <| Cert.prune 2 6 <| Cert.branch 4 [
Cert.prune 8 4 <| Cert.prune 5 4 <| Cert.prune 6 4 <| Cert.prune3 8 3 4 <| Cert.empty 8,
Cert.prune 8 4 <| Cert.prune 5 4 <| Cert.prune 6 4 <| Cert.prune3 8 3 4 <| Cert.empty 8],
Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 6 3 <| Cert.prune 4 3 <| Cert.prune 6 4 <| Cert.prune 5 3 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 5 4 <| Cert.prune 7 8 <| Cert.prune 2 7 <| Cert.branch 4 [
Cert.prune 8 4 <| Cert.prune 5 4 <| Cert.prune 7 4 <| Cert.prune3 8 3 4 <| Cert.empty 8,
Cert.prune 8 4 <| Cert.prune 5 4 <| Cert.prune 7 4 <| Cert.prune3 8 3 4 <| Cert.empty 8]])

theorem verified544A : pass twelve[5] [[6404, 5664, 1609, 2452, 584, 386, 4372, 4648, 1129, 2198, 262, 521, 195], [5636, 4896, 2441, 1236, 776, 2114, 4392, 4620, 1110, 2195, 265, 548, 195], [7172, 4880, 2441, 1636, 194, 776, 4376, 4628, 1126, 2218, 265, 517, 195], [5636, 6416, 1225, 2852, 578, 392, 4372, 4644, 1130, 2201, 261, 522, 195], [5636, 6416, 2441, 1636, 578, 392, 4376, 4644, 1126, 2201, 265, 518, 195], [5380, 6664, 2641, 1442, 388, 584, 4388, 6168, 601, 1318, 521, 134, 195], [6660, 4872, 1425, 1250, 580, 2312, 4376, 6156, 614, 1299, 524, 161, 195], [5380, 6408, 2705, 1634, 324, 648, 4376, 5156, 595, 2348, 137, 518, 195], [5636, 6408, 2449, 1634, 580, 392, 4376, 5156, 614, 2329, 137, 518, 195], [5636, 5384, 2449, 2722, 580, 328, 4400, 5132, 614, 2329, 131, 524, 195], [6404, 5640, 1617, 2466, 388, 584, 4388, 4632, 1113, 2214, 262, 521, 195], [5636, 6408, 2449, 1634, 580, 392, 4376, 4644, 1126, 2201, 265, 518, 195]]
    (allowed twelve[5] sideD[4] sideD[4]) ac544A = true := by decide +kernel

#print axioms verified544A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
