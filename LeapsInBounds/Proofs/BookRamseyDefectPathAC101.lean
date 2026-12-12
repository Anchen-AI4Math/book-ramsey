module
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

/-- The candidate left after the thirteen-row cuts for t=10. -/
def candidate : J → ℕ := fun i =>
  ([5634,2437,1610,2276,4352,776,4364,5130,626,2341,133,522,209] : List ℕ).getD i.val 0

/-- Partition the complement of the candidate by the first different row. -/
def firstDiff (i j : J) : List ℕ :=
  let D := allowed twelve[10] sideE[0] sideD[1] j
  if j < i then [candidate j] else if i = j then D.filter (· != candidate j) else D

def test10_1_0 : Cert :=
  Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 4 12 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 11 4 <| Cert.prune 5 10 <| Cert.prune 0 12 <| Cert.prune 5 11 <| Cert.prune 11 5 <| Cert.prune 0 6 <| Cert.prune 6 0 <| Cert.branch 4 [
    Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 5 4 <| Cert.prune3 0 4 12 <| Cert.prune 1 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 8 0 <| Cert.prune3 6 4 12 <| Cert.prune 0 6 <| Cert.prune3 7 4 12 <| Cert.prune3 8 4 12 <| Cert.branch 0 [
    Cert.prune 1 0 <| Cert.prune 7 0 <| Cert.prune 2 0 <| Cert.prune 11 0 <| Cert.prune 5 7 <| Cert.prune 8 0 <| Cert.prune 1 7 <| Cert.prune 2 1 <| Cert.prune 9 1 <| Cert.prune3 7 0 12 <| Cert.empty 7,
    Cert.prune 1 0 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 11 0 <| Cert.prune 6 0 <| Cert.prune 9 0 <| Cert.prune 5 8 <| Cert.prune 7 0 <| Cert.prune 6 8 <| Cert.prune 5 6 <| Cert.prune 9 8 <| Cert.prune 5 9 <| Cert.prune 3 5 <| Cert.prune 7 5 <| Cert.prune 11 5 <| Cert.prune 1 8 <| Cert.prune 2 1 <| Cert.prune 3 9 <| Cert.branch 8 [
    Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune 9 8 <| Cert.prune 7 3 <| Cert.branch 7 [
    Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 10 7 <| Cert.prune 2 10 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 6 3 <| Cert.prune3 3 5 9 <| Cert.prune 11 3 <| Cert.prune 2 11 <| Cert.prune 6 2 <| Cert.prune 10 3 <| Cert.prune 1 10 <| Cert.prune3 10 2 3 <| Cert.empty 10,
    Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 10 7 <| Cert.prune 6 2 <| Cert.prune 11 1 <| Cert.branch 1 [
    Cert.prune 6 1 <| Cert.prune 3 6 <| Cert.prune 9 1 <| Cert.prune3 3 5 9 <| Cert.prune 2 3 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune3 10 3 7 <| Cert.empty 10,
    Cert.prune 6 1 <| Cert.prune 3 6 <| Cert.prune 9 1 <| Cert.prune3 11 1 9 <| Cert.empty 11]],
    Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 9 8 <| Cert.prune 3 9 <| Cert.branch 9 [
    Cert.prune 2 9 <| Cert.prune 1 9 <| Cert.prune 7 1 <| Cert.prune 3 7 <| Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune3 11 1 9 <| Cert.empty 11,
    Cert.prune 2 9 <| Cert.prune 1 9 <| Cert.branch 6 [
    Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 1 6 <| Cert.prune 7 3 <| Cert.branch 3 [
    Cert.prune 11 3 <| Cert.prune 1 11 <| Cert.prune 2 3 <| Cert.prune 10 3 <| Cert.prune3 2 9 11 <| Cert.prune 1 2 <| Cert.prune 7 1 <| Cert.prune 10 1 <| Cert.prune3 10 3 7 <| Cert.empty 10,
    Cert.prune 10 3 <| Cert.prune 1 10 <| Cert.prune 2 3 <| Cert.prune 11 3 <| Cert.prune3 2 3 9 <| Cert.prune 1 2 <| Cert.prune 7 1 <| Cert.prune 11 1 <| Cert.prune3 10 1 2 <| Cert.empty 10],
    Cert.prune 1 6 <| Cert.prune 2 1 <| Cert.prune 3 6 <| Cert.prune 7 2 <| Cert.prune 10 1 <| Cert.prune 10 7 <| Cert.prune 2 10 <| Cert.prune 11 2 <| Cert.prune 3 10 <| Cert.prune3 10 1 2 <| Cert.empty 10,
    Cert.prune 1 6 <| Cert.prune 2 1 <| Cert.prune 2 6 <| Cert.empty 2]]],
    Cert.prune 11 0 <| Cert.prune 7 0 <| Cert.prune 8 0 <| Cert.prune 1 0 <| Cert.branch 10 [
    Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune 7 10 <| Cert.prune 3 7 <| Cert.branch 7 [
    Cert.prune 1 7 <| Cert.prune 5 7 <| Cert.prune 2 7 <| Cert.prune 6 7 <| Cert.prune3 1 7 10 <| Cert.empty 1,
    Cert.prune 2 7 <| Cert.prune 5 7 <| Cert.prune 1 7 <| Cert.prune 6 7 <| Cert.prune3 2 7 10 <| Cert.empty 2,
    Cert.prune 5 7 <| Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 2 1 <| Cert.prune3 5 7 10 <| Cert.prune 11 5 <| Cert.prune3 6 7 12 <| Cert.branch 5 [
    Cert.prune 6 5 <| Cert.prune 3 5 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune3 3 5 7 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 1 2 <| Cert.branch 6 [
    Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 11 1 <| Cert.prune 9 11 <| Cert.prune 1 9 <| Cert.prune 2 1 <| Cert.prune 8 1 <| Cert.prune3 11 0 9 <| Cert.empty 11,
    Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 8 1 <| Cert.prune 9 8 <| Cert.prune 1 9 <| Cert.prune 2 1 <| Cert.prune 11 1 <| Cert.prune3 11 0 1 <| Cert.empty 11],
    Cert.prune 3 5 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 6 5 <| Cert.prune 8 3 <| Cert.prune3 3 5 7 <| Cert.prune 6 3 <| Cert.prune 9 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 1 2 <| Cert.branch 6 [
    Cert.prune 9 6 <| Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune 11 9 <| Cert.prune 1 11 <| Cert.prune 2 1 <| Cert.prune 8 1 <| Cert.prune3 11 0 1 <| Cert.empty 11,
    Cert.prune 1 6 <| Cert.prune 2 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 11 1 <| Cert.prune3 9 0 1 <| Cert.empty 9],
    Cert.prune 3 5 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 6 5 <| Cert.prune 6 8 <| Cert.empty 6]],
    Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 1 10 <| Cert.prune 7 10 <| Cert.prune 2 7 <| Cert.prune 11 3 <| Cert.branch 7 [
    Cert.prune 1 7 <| Cert.prune 5 7 <| Cert.prune 3 7 <| Cert.prune 6 7 <| Cert.prune3 1 7 10 <| Cert.empty 1,
    Cert.prune 5 7 <| Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune 6 7 <| Cert.prune3 3 7 10 <| Cert.empty 3,
    Cert.prune 5 7 <| Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune3 5 7 10 <| Cert.prune 11 5 <| Cert.prune 9 11 <| Cert.prune3 6 7 12 <| Cert.prune 2 6 <| Cert.branch 11 [
    Cert.prune 2 11 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 8 9 <| Cert.empty 8,
    Cert.prune 1 11 <| Cert.prune 9 11 <| Cert.prune 2 9 <| Cert.prune3 9 0 11 <| Cert.prune 1 9 <| Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 5 9 <| Cert.prune 6 5 <| Cert.prune 8 6 <| Cert.prune 5 8 <| Cert.empty 5]],
    Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 1 10 <| Cert.prune 7 10 <| Cert.prune 9 1 <| Cert.prune 1 7 <| Cert.prune 11 3 <| Cert.branch 1 [
    Cert.prune 2 1 <| Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 8 6 <| Cert.prune 3 8 <| Cert.prune 11 1 <| Cert.prune 2 6 <| Cert.prune 2 8 <| Cert.prune 5 8 <| Cert.prune 11 2 <| Cert.prune 9 11 <| Cert.prune 5 9 <| Cert.prune 2 9 <| Cert.prune 7 2 <| Cert.prune 3 2 <| Cert.prune3 10 2 3 <| Cert.empty 10,
    Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 2 1 <| Cert.prune 11 1 <| Cert.prune 2 11 <| Cert.prune 5 11 <| Cert.prune 2 6 <| Cert.prune 3 2 <| Cert.prune3 9 0 11 <| Cert.empty 9,
    Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 2 1 <| Cert.prune 11 1 <| Cert.prune 2 11 <| Cert.prune 5 11 <| Cert.prune 3 2 <| Cert.prune3 9 0 11 <| Cert.empty 9]]],
    Cert.prune 9 4 <| Cert.prune 8 4 <| Cert.prune 5 9 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.prune3 0 4 12 <| Cert.prune 8 0 <| Cert.prune 6 0 <| Cert.prune 1 0 <| Cert.prune 7 0 <| Cert.prune3 7 4 12 <| Cert.branch 0 [
    Cert.prune 1 0 <| Cert.prune 7 0 <| Cert.prune 2 0 <| Cert.prune 11 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 5 7 <| Cert.prune 6 0 <| Cert.prune 8 0 <| Cert.prune 1 7 <| Cert.prune 2 1 <| Cert.prune 2 9 <| Cert.prune 3 5 <| Cert.prune3 7 0 12 <| Cert.empty 7,
    Cert.prune 1 0 <| Cert.prune 2 0 <| Cert.prune 8 0 <| Cert.prune 11 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 5 8 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 6 8 <| Cert.prune 5 6 <| Cert.prune 7 5 <| Cert.prune 3 5 <| Cert.prune 11 5 <| Cert.prune 1 8 <| Cert.prune 2 1 <| Cert.branch 8 [
    Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 6 8 <| Cert.prune 2 6 <| Cert.prune 9 8 <| Cert.prune 1 2 <| Cert.prune3 6 5 8 <| Cert.prune 3 6 <| Cert.prune 1 6 <| Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.fail [0, 5, 6, 8],
    Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune 6 8 <| Cert.prune 9 8 <| Cert.prune 3 9 <| Cert.prune 7 3 <| Cert.prune3 6 5 8 <| Cert.empty 6],
    Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 7 0 <| Cert.prune 2 9 <| Cert.prune 8 1 <| Cert.branch 9 [
    Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 1 9 <| Cert.prune 11 9 <| Cert.prune 8 1 <| Cert.prune 6 8 <| Cert.prune 8 2 <| Cert.prune 5 8 <| Cert.prune3 11 4 9 <| Cert.prune 3 11 <| Cert.prune 5 11 <| Cert.prune 10 3 <| Cert.branch 5 [
    Cert.prune 7 5 <| Cert.prune 6 5 <| Cert.prune 3 5 <| Cert.prune 7 3 <| Cert.prune 2 3 <| Cert.prune 1 2 <| Cert.branch 3 [
    Cert.prune 6 3 <| Cert.prune 2 6 <| Cert.prune 1 6 <| Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune 11 2 <| Cert.prune 1 11 <| Cert.prune3 6 3 5 <| Cert.empty 6,
    Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune 6 3 <| Cert.prune3 6 5 8 <| Cert.empty 6],
    Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 1 6 <| Cert.prune 2 1 <| Cert.prune 3 5 <| Cert.prune 6 3 <| Cert.prune 8 6 <| Cert.prune 2 8 <| Cert.prune 1 2 <| Cert.prune 3 8 <| Cert.prune 7 3 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune3 7 3 5 <| Cert.empty 7],
    Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 1 9 <| Cert.prune 8 9 <| Cert.prune 11 9 <| Cert.prune3 11 4 9 <| Cert.prune 2 11 <| Cert.branch 10 [
    Cert.prune 1 10 <| Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 7 10 <| Cert.prune 8 1 <| Cert.prune 6 8 <| Cert.prune3 7 10 12 <| Cert.prune 5 7 <| Cert.prune 3 7 <| Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 2 <| Cert.prune 8 3 <| Cert.prune 5 8 <| Cert.prune 11 3 <| Cert.prune3 1 0 10 <| Cert.prune 6 1 <| Cert.prune 11 1 <| Cert.prune 5 11 <| Cert.prune 6 5 <| Cert.prune3 11 4 5 <| Cert.empty 11,
    Cert.prune 2 10 <| Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.prune 7 10 <| Cert.prune3 7 10 12 <| Cert.prune 5 7 <| Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 6 7 <| Cert.prune 8 1 <| Cert.prune 6 1 <| Cert.prune 8 3 <| Cert.prune 5 8 <| Cert.prune 6 8 <| Cert.prune 5 6 <| Cert.prune 11 5 <| Cert.branch 1 [
    Cert.prune 3 1 <| Cert.prune 6 1 <| Cert.prune 2 6 <| Cert.prune 8 1 <| Cert.prune 2 8 <| Cert.empty 2,
    Cert.prune 11 1 <| Cert.prune 3 1 <| Cert.prune 6 1 <| Cert.prune3 2 9 11 <| Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 8 2 <| Cert.prune3 8 3 5 <| Cert.empty 8],
    Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 1 10 <| Cert.prune 7 10 <| Cert.prune 11 3 <| Cert.prune 1 2 <| Cert.prune 11 1 <| Cert.prune 5 11 <| Cert.prune3 7 10 12 <| Cert.prune 1 7 <| Cert.prune 6 1 <| Cert.prune 2 1 <| Cert.prune 2 7 <| Cert.empty 2],
    Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 1 9 <| Cert.prune 8 9 <| Cert.prune 11 9 <| Cert.prune3 11 4 9 <| Cert.prune 1 11 <| Cert.branch 10 [
    Cert.prune 2 10 <| Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.prune 8 1 <| Cert.prune 5 8 <| Cert.prune 7 10 <| Cert.prune 2 3 <| Cert.prune 3 2 <| Cert.prune 6 2 <| Cert.prune 6 8 <| Cert.prune3 1 0 10 <| Cert.empty 1,
    Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune 7 10 <| Cert.prune3 7 10 12 <| Cert.prune 5 7 <| Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 6 7 <| Cert.branch 1 [
    Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 3 6 <| Cert.prune 5 8 <| Cert.branch 3 [
    Cert.prune 8 3 <| Cert.prune 2 3 <| Cert.prune 11 3 <| Cert.prune3 5 3 8 <| Cert.prune 6 5 <| Cert.prune 2 6 <| Cert.prune 11 2 <| Cert.prune3 9 3 5 <| Cert.empty 9,
    Cert.prune 11 3 <| Cert.prune 5 11 <| Cert.prune 6 5 <| Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune3 9 2 3 <| Cert.empty 9],
    Cert.prune 8 1 <| Cert.prune 6 1 <| Cert.prune 2 8 <| Cert.branch 2 [
    Cert.prune 8 2 <| Cert.prune 3 2 <| Cert.prune 6 3 <| Cert.prune 3 8 <| Cert.prune 11 3 <| Cert.prune 5 11 <| Cert.prune3 11 3 9 <| Cert.empty 11,
    Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 11 2 <| Cert.prune 5 11 <| Cert.prune 8 3 <| Cert.prune3 11 2 9 <| Cert.empty 11]],
    Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 1 10 <| Cert.prune 2 1 <| Cert.prune 11 2 <| Cert.prune 5 11 <| Cert.prune 7 10 <| Cert.prune 1 2 <| Cert.prune 8 1 <| Cert.prune 6 8 <| Cert.prune 1 6 <| Cert.prune 7 1 <| Cert.prune 2 1 <| Cert.prune 8 2 <| Cert.prune 3 2 <| Cert.prune 6 3 <| Cert.prune 3 8 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune3 11 2 9 <| Cert.empty 11]],
    Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 7 0 <| Cert.prune 2 9 <| Cert.prune 8 1 <| Cert.branch 9 [
    Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 1 9 <| Cert.prune 8 1 <| Cert.prune 8 2 <| Cert.prune 5 8 <| Cert.prune3 1 0 9 <| Cert.prune 2 1 <| Cert.branch 5 [
    Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 3 5 <| Cert.prune 11 5 <| Cert.prune 7 3 <| Cert.branch 7 [
    Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 10 7 <| Cert.prune 2 10 <| Cert.prune 1 2 <| Cert.prune 10 1 <| Cert.prune 3 10 <| Cert.prune 8 1 <| Cert.prune 11 3 <| Cert.prune3 3 5 10 <| Cert.empty 3,
    Cert.prune 2 7 <| Cert.prune 1 7 <| Cert.prune 10 7 <| Cert.prune 1 10 <| Cert.prune 2 1 <| Cert.prune 11 2 <| Cert.prune 3 2 <| Cert.prune 10 2 <| Cert.prune 6 2 <| Cert.prune 8 2 <| Cert.prune3 3 7 10 <| Cert.empty 3],
    Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 3 5 <| Cert.prune 11 5 <| Cert.prune 6 3 <| Cert.prune 8 6 <| Cert.prune 3 8 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune 10 7 <| Cert.prune 2 7 <| Cert.prune 3 10 <| Cert.prune 11 3 <| Cert.prune 2 11 <| Cert.prune 1 2 <| Cert.prune 1 10 <| Cert.empty 1,
    Cert.prune 11 5 <| Cert.prune 2 11 <| Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 3 11 <| Cert.prune 1 2 <| Cert.prune 1 11 <| Cert.empty 1],
    Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 1 9 <| Cert.prune 8 9 <| Cert.prune3 2 0 9 <| Cert.branch 10 [
    Cert.prune 2 10 <| Cert.prune 7 10 <| Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.prune 3 7 <| Cert.prune 8 3 <| Cert.prune 5 8 <| Cert.branch 3 [
    Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 2 6 <| Cert.branch 8 [
    Cert.prune 1 8 <| Cert.prune 2 1 <| Cert.prune 11 2 <| Cert.prune 5 11 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune3 2 1 10 <| Cert.prune 6 2 <| Cert.prune 5 6 <| Cert.prune 7 2 <| Cert.fail [0, 1, 8, 9],
    Cert.prune 2 8 <| Cert.prune 7 2 <| Cert.prune 1 2 <| Cert.prune 5 7 <| Cert.prune 6 2 <| Cert.prune 11 2 <| Cert.prune3 10 2 7 <| Cert.empty 10],
    Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune 5 3 <| Cert.prune 1 8 <| Cert.prune 11 3 <| Cert.prune 7 5 <| Cert.prune3 5 3 8 <| Cert.prune 6 5 <| Cert.prune 1 6 <| Cert.prune 2 1 <| Cert.prune 2 6 <| Cert.empty 2,
    Cert.prune 11 3 <| Cert.prune 6 3 <| Cert.prune 2 11 <| Cert.prune 5 11 <| Cert.prune 8 3 <| Cert.prune 1 11 <| Cert.prune 6 8 <| Cert.prune 5 6 <| Cert.prune 7 5 <| Cert.branch 6 [
    Cert.prune 1 6 <| Cert.prune 2 1 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune3 10 2 7 <| Cert.empty 10,
    Cert.prune 8 6 <| Cert.prune 1 8 <| Cert.prune 2 1 <| Cert.prune 7 1 <| Cert.prune3 10 2 7 <| Cert.empty 10]],
    Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 7 10 <| Cert.prune 1 10 <| Cert.prune 2 7 <| Cert.prune 11 3 <| Cert.prune3 11 9 10 <| Cert.prune 1 11 <| Cert.prune 2 1 <| Cert.prune 11 2 <| Cert.prune 5 11 <| Cert.prune 8 11 <| Cert.prune 5 8 <| Cert.branch 2 [
    Cert.prune 6 2 <| Cert.prune 8 2 <| Cert.branch 5 [
    Cert.prune 6 5 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 7 5 <| Cert.prune3 8 5 6 <| Cert.prune 1 8 <| Cert.prune 3 1 <| Cert.prune 7 1 <| Cert.prune3 10 3 7 <| Cert.empty 10,
    Cert.prune 7 5 <| Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune 6 5 <| Cert.branch 1 [
    Cert.prune 3 1 <| Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.fail [0, 1, 2, 6],
    Cert.prune 3 1 <| Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.fail [0, 1, 8, 9]]],
    Cert.prune 6 2 <| Cert.prune 8 2 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.branch 1 [
    Cert.prune 3 1 <| Cert.prune 6 3 <| Cert.prune 7 3 <| Cert.prune 5 6 <| Cert.prune3 10 3 7 <| Cert.empty 10,
    Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 3 1 <| Cert.prune 5 6 <| Cert.prune3 10 1 7 <| Cert.empty 10]],
    Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune 2 10 <| Cert.prune 7 10 <| Cert.prune 1 7 <| Cert.prune 8 1 <| Cert.prune 6 1 <| Cert.prune 11 3 <| Cert.prune 6 8 <| Cert.branch 1 [
    Cert.prune 2 1 <| Cert.prune 8 1 <| Cert.prune 5 8 <| Cert.prune 3 8 <| Cert.prune 6 1 <| Cert.prune 11 2 <| Cert.prune 6 3 <| Cert.prune 5 6 <| Cert.prune 2 6 <| Cert.prune 7 2 <| Cert.prune3 10 2 3 <| Cert.empty 10,
    Cert.prune 11 1 <| Cert.prune 5 11 <| Cert.prune 6 1 <| Cert.prune 2 11 <| Cert.prune 5 6 <| Cert.prune 8 6 <| Cert.prune 5 8 <| Cert.prune 7 5 <| Cert.prune3 11 0 1 <| Cert.empty 11]],
    Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 1 9 <| Cert.prune 8 9 <| Cert.branch 10 [
    Cert.prune 2 10 <| Cert.prune 7 10 <| Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune 3 7 <| Cert.prune 2 3 <| Cert.prune 7 2 <| Cert.branch 7 [
    Cert.prune 5 7 <| Cert.prune 1 7 <| Cert.prune 6 7 <| Cert.prune3 1 7 10 <| Cert.empty 1,
    Cert.prune 1 7 <| Cert.prune 5 7 <| Cert.prune 6 1 <| Cert.prune 8 6 <| Cert.prune 5 8 <| Cert.prune 3 5 <| Cert.prune 6 5 <| Cert.prune 11 5 <| Cert.prune 1 8 <| Cert.prune 2 1 <| Cert.prune 11 1 <| Cert.prune 3 11 <| Cert.prune 6 2 <| Cert.prune 8 2 <| Cert.fail [2, 3, 8, 9]],
    Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 7 10 <| Cert.prune 1 10 <| Cert.prune 2 7 <| Cert.prune 6 2 <| Cert.prune 3 2 <| Cert.prune 7 3 <| Cert.prune 11 3 <| Cert.branch 3 [
    Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune 5 8 <| Cert.prune 2 3 <| Cert.branch 2 [
    Cert.prune 1 2 <| Cert.prune 11 1 <| Cert.prune 6 2 <| Cert.prune 5 6 <| Cert.prune 1 6 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune3 10 1 7 <| Cert.empty 10,
    Cert.prune 11 2 <| Cert.prune 1 11 <| Cert.prune 8 2 <| Cert.prune 6 8 <| Cert.prune 1 6 <| Cert.prune 5 6 <| Cert.prune 7 1 <| Cert.prune3 10 1 7 <| Cert.empty 10],
    Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune 5 6 <| Cert.prune 2 3 <| Cert.prune 1 8 <| Cert.prune3 2 3 9 <| Cert.prune 1 2 <| Cert.prune 11 1 <| Cert.prune 6 2 <| Cert.prune 1 6 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 5 8 <| Cert.prune3 10 1 7 <| Cert.empty 10],
    Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.prune 2 1 <| Cert.prune 2 3 <| Cert.empty 2]]]]

def test10_1_1 : Cert :=
  Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 1 0 <| Cert.prune 7 0 <| Cert.prune 11 0 <| Cert.prune 6 0 <| Cert.prune 10 0 <| Cert.prune 4 12 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 11 4 <| Cert.prune 5 10 <| Cert.prune 5 11 <| Cert.prune 8 6 <| Cert.prune 11 5 <| Cert.prune 1 9 <| Cert.prune 9 1 <| Cert.prune3 4 0 12 <| Cert.prune 9 4 <| Cert.prune 8 4 <| Cert.prune 5 4 <| Cert.branch 10 [
    Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune 7 10 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune3 1 0 10 <| Cert.prune 2 1 <| Cert.prune 6 1 <| Cert.prune 11 1 <| Cert.prune 8 1 <| Cert.prune 7 1 <| Cert.prune 2 6 <| Cert.prune 3 2 <| Cert.prune 6 3 <| Cert.prune 5 6 <| Cert.prune 8 6 <| Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune 3 2 <| Cert.empty 3,
    Cert.prune 2 10 <| Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.prune 7 10 <| Cert.prune3 7 10 12 <| Cert.prune 5 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 1 7 <| Cert.prune 6 7 <| Cert.prune 8 1 <| Cert.branch 1 [
    Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 11 1 <| Cert.prune 2 1 <| Cert.prune 3 1 <| Cert.prune 9 1 <| Cert.prune 8 6 <| Cert.prune 3 8 <| Cert.prune 9 3 <| Cert.prune 2 9 <| Cert.prune 5 8 <| Cert.prune 5 9 <| Cert.prune 11 3 <| Cert.prune3 9 2 3 <| Cert.empty 9,
    Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 11 1 <| Cert.prune 3 6 <| Cert.prune 2 1 <| Cert.prune 2 6 <| Cert.branch 6 [
    Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 8 2 <| Cert.prune 3 5 <| Cert.prune 11 3 <| Cert.prune 3 8 <| Cert.prune 9 3 <| Cert.prune3 5 3 4 <| Cert.empty 5,
    Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.branch 2 [
    Cert.prune 3 2 <| Cert.prune 11 3 <| Cert.prune 5 11 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.branch 3 [
    Cert.prune 8 3 <| Cert.prune 5 8 <| Cert.prune 9 3 <| Cert.fail [2, 3, 8, 9],
    Cert.prune 8 3 <| Cert.prune 5 8 <| Cert.prune 9 3 <| Cert.fail [1, 2, 3, 9]],
    Cert.prune 9 2 <| Cert.prune 5 9 <| Cert.prune 8 5 <| Cert.prune 11 2 <| Cert.prune 3 11 <| Cert.fail [2, 3, 8, 9],
    Cert.prune 8 2 <| Cert.prune 5 8 <| Cert.prune 9 5 <| Cert.prune 11 2 <| Cert.prune 3 11 <| Cert.prune3 11 2 9 <| Cert.empty 11]],
    Cert.prune 9 1 <| Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 11 1 <| Cert.prune 2 9 <| Cert.prune 3 1 <| Cert.branch 9 [
    Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune 11 9 <| Cert.prune 6 5 <| Cert.prune3 11 1 9 <| Cert.prune 2 11 <| Cert.prune 5 11 <| Cert.prune 8 5 <| Cert.prune 3 8 <| Cert.prune 6 2 <| Cert.prune3 8 2 3 <| Cert.empty 8,
    Cert.prune 5 9 <| Cert.prune 3 9 <| Cert.prune 11 9 <| Cert.prune3 11 1 9 <| Cert.prune 2 11 <| Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 8 5 <| Cert.fail [0, 1, 9, 11]]],
    Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 1 10 <| Cert.prune 2 1 <| Cert.prune 7 10 <| Cert.prune 11 2 <| Cert.prune 6 2 <| Cert.prune 1 2 <| Cert.prune 11 1 <| Cert.prune 5 11 <| Cert.prune3 7 10 12 <| Cert.prune 3 7 <| Cert.prune 5 7 <| Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 1 2 <| Cert.empty 1]

def test10_1_2 : Cert :=
  Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 2 1 <| Cert.prune 8 1 <| Cert.prune 7 1 <| Cert.prune 11 1 <| Cert.prune 9 1 <| Cert.prune 6 0 <| Cert.prune 6 1 <| Cert.prune 10 0 <| Cert.prune 8 0 <| Cert.prune 4 12 <| Cert.prune 6 4 <| Cert.prune 9 0 <| Cert.prune 5 10 <| Cert.prune 10 1 <| Cert.prune 7 0 <| Cert.prune 11 0 <| Cert.prune 3 1 <| Cert.prune 7 4 <| Cert.prune 11 4 <| Cert.prune 8 6 <| Cert.prune 5 11 <| Cert.prune 3 2 <| Cert.prune3 4 0 12 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 5 4 <| Cert.prune 3 9 <| Cert.branch 10 [
    Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune3 7 10 12 <| Cert.prune 5 7 <| Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.branch 6 [
    Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 8 5 <| Cert.prune 9 2 <| Cert.prune 11 2 <| Cert.prune 3 2 <| Cert.prune3 9 5 8 <| Cert.empty 9,
    Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 9 2 <| Cert.prune 5 9 <| Cert.prune 5 6 <| Cert.prune 8 5 <| Cert.prune 11 5 <| Cert.prune3 3 5 9 <| Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune 11 2 <| Cert.fail [3, 5, 8, 9],
    Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 9 2 <| Cert.prune3 5 4 6 <| Cert.prune 8 5 <| Cert.branch 2 [
    Cert.prune 8 2 <| Cert.prune 3 8 <| Cert.prune 11 2 <| Cert.prune3 9 1 2 <| Cert.prune 3 9 <| Cert.prune 5 3 <| Cert.prune 11 3 <| Cert.fail [1, 2, 8, 9],
    Cert.prune 11 2 <| Cert.prune 5 11 <| Cert.prune 8 2 <| Cert.prune 3 8 <| Cert.prune 9 3 <| Cert.prune3 11 2 9 <| Cert.empty 11]],
    Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 11 2 <| Cert.prune 5 11 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune3 7 10 12 <| Cert.empty 7]

def test10_1_3 : Cert :=
  Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 1 <| Cert.prune 6 2 <| Cert.prune 7 1 <| Cert.prune 11 1 <| Cert.prune 9 1 <| Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune 10 0 <| Cert.prune 10 2 <| Cert.prune 5 10 <| Cert.prune 4 12 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 9 2 <| Cert.prune 6 0 <| Cert.prune 6 1 <| Cert.prune 7 0 <| Cert.prune 7 2 <| Cert.prune 11 0 <| Cert.prune 11 2 <| Cert.prune 3 1 <| Cert.prune 3 10 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 11 4 <| Cert.prune 3 6 <| Cert.prune 5 11 <| Cert.prune 3 9 <| Cert.prune3 4 0 12 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 5 4 <| Cert.prune3 7 10 12 <| Cert.prune 5 7 <| Cert.prune 3 7 <| Cert.prune 6 3 <| Cert.prune 5 6 <| Cert.prune 9 3 <| Cert.prune 5 9 <| Cert.prune3 3 1 9 <| Cert.prune 8 3 <| Cert.prune 5 8 <| Cert.prune 11 3 <| Cert.fail [1, 2, 3, 9]

def test10_1_4 : Cert :=
  Cert.unary 4 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 1 <| Cert.prune 6 2 <| Cert.prune 7 1 <| Cert.prune 11 1 <| Cert.prune 9 1 <| Cert.prune 9 3 <| Cert.prune 6 3 <| Cert.prune 8 6 <| Cert.prune 5 6 <| Cert.prune 7 3 <| Cert.prune 11 3 <| Cert.prune 5 7 <| Cert.prune 10 0 <| Cert.prune 4 12 <| Cert.prune 8 0 <| Cert.prune 4 8 <| Cert.empty 4

def test10_1_5 : Cert :=
  Cert.unary 5 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 1 <| Cert.prune 6 2 <| Cert.prune 7 1 <| Cert.prune 11 1 <| Cert.prune 9 1 <| Cert.prune 9 3 <| Cert.prune 8 4 <| Cert.prune 6 3 <| Cert.prune 5 6 <| Cert.prune 7 3 <| Cert.prune 11 3 <| Cert.prune 5 7 <| Cert.prune 10 0 <| Cert.prune 10 2 <| Cert.prune 5 4 <| Cert.prune 8 6 <| Cert.prune 5 10 <| Cert.prune 5 11 <| Cert.empty 5

def test10_1_6 : Cert :=
  Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 1 <| Cert.prune 6 2 <| Cert.prune 6 3 <| Cert.empty 6

def test10_1_7 : Cert :=
  Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 6 <| Cert.prune 9 5 <| Cert.prune 7 1 <| Cert.prune 7 3 <| Cert.empty 7

def test10_1_8 : Cert :=
  Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 6 <| Cert.prune 9 5 <| Cert.prune 11 1 <| Cert.prune 11 3 <| Cert.prune 8 0 <| Cert.prune 8 1 <| Cert.empty 8

def test10_1_9 : Cert :=
  Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 9 5 <| Cert.prune 11 1 <| Cert.prune 11 3 <| Cert.prune 9 0 <| Cert.prune 9 2 <| Cert.empty 9

def test10_1_10 : Cert :=
  Cert.unary 10 <| Cert.unary 11 <| Cert.prune 11 1 <| Cert.prune 11 3 <| Cert.prune 10 0 <| Cert.prune 10 2 <| Cert.empty 10

def test10_1_11 : Cert :=
  Cert.unary 11 <| Cert.prune 11 1 <| Cert.prune 11 3 <| Cert.empty 11

def test10_1_12 : Cert :=
  Cert.empty 12

def tests10 : List Cert := [test10_1_0, test10_1_1, test10_1_2, test10_1_3, test10_1_4, test10_1_5, test10_1_6, test10_1_7, test10_1_8, test10_1_9, test10_1_10, test10_1_11, test10_1_12]

theorem ok10_1 : ∀ i : J, check twelve[10] (firstDiff i)
    (tests10.getD i.val (.empty 0)) = true := by decide +kernel

theorem unique10 (f : J → ℕ) (hf : Fit twelve[10] sideE[0] sideD[1] f) :
    f = candidate := by
  by_contra hn
  let bad := Finset.univ.filter (fun j : J => f j ≠ candidate j)
  have hne : bad.Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let i := bad.min' hne
  have hi : f i ≠ candidate i := (Finset.mem_filter.mp (Finset.min'_mem bad hne)).2
  apply checkAt_sound (ok10_1 i) hf
  intro j
  by_cases hji : j < i
  · have he : f j = candidate j := by
      by_contra he
      have le : i ≤ j := Finset.min'_le bad j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      exact not_lt_of_ge le hji
    simp [firstDiff,hji,he]
  by_cases h : i = j
  · subst j
    simpa [firstDiff,hi] using hf.1 i
  · simpa [firstDiff,hji,h] using hf.1 j

#print axioms unique10
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
