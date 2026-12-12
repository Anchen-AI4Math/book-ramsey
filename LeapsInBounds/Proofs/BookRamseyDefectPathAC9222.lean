module
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192


def cand9 : J → ℕ := fun i =>
  ([5634,901,3146,2468,4352,584,4388,5130,602,2339,133,524,209] : List ℕ).getD i.val 0

def diff9 (i j : J) : List ℕ :=
  let D := allowed twelve[9] sideF[2] sideC[2] j
  if j < i then [cand9 j] else if i = j then D.filter (· != cand9 j) else D

def test9_22_1 : Cert :=
  Cert.unary 1 <| Cert.unary 3 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 10 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 7 0 <| Cert.prune 11 0 <| Cert.prune 6 0 <| Cert.prune 1 0 <| Cert.prune 11 4 <| Cert.prune 4 10 <| Cert.prune 10 4 <| Cert.prune 5 10 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 2 8 <| Cert.prune 1 9 <| Cert.prune 11 5 <| Cert.prune3 7 0 12 <| Cert.prune3 1 0 12 <| Cert.branch 4 [
    Cert.prune 6 4 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 7 4 <| Cert.prune 3 8 <| Cert.prune3 6 4 12 <| Cert.empty 6,
    Cert.prune 7 4 <| Cert.prune 1 7 <| Cert.prune 6 4 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 5 7 <| Cert.prune 6 1 <| Cert.prune 2 6 <| Cert.prune 9 1 <| Cert.prune 3 8 <| Cert.prune3 7 4 12 <| Cert.empty 7,
    Cert.prune 8 4 <| Cert.prune 6 4 <| Cert.prune 9 4 <| Cert.prune 5 8 <| Cert.prune 7 4 <| Cert.branch 8 [
    Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 6 8 <| Cert.prune 9 1 <| Cert.prune 2 1 <| Cert.prune 6 2 <| Cert.branch 9 [
    Cert.prune 2 9 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 7 2 <| Cert.prune 3 10 <| Cert.prune 5 9 <| Cert.prune 1 2 <| Cert.prune 3 9 <| Cert.prune 5 10 <| Cert.prune 6 2 <| Cert.prune 1 11 <| Cert.prune3 1 2 8 <| Cert.prune 6 1 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 7 1 <| Cert.fail [0, 1, 2, 9],
    Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune 5 9 <| Cert.prune 7 3 <| Cert.prune 6 3 <| Cert.prune 11 5 <| Cert.prune3 1 8 9 <| Cert.prune 7 1 <| Cert.prune 11 1 <| Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune 6 7 <| Cert.prune 5 6 <| Cert.prune 1 6 <| Cert.prune 10 1 <| Cert.prune3 10 0 1 <| Cert.empty 10,
    Cert.prune 5 9 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 11 5 <| Cert.branch 5 [
    Cert.prune 3 5 <| Cert.prune 7 5 <| Cert.prune 6 3 <| Cert.prune 10 5 <| Cert.prune 7 3 <| Cert.prune3 3 5 9 <| Cert.prune 10 3 <| Cert.prune 2 10 <| Cert.prune 11 3 <| Cert.prune 1 11 <| Cert.prune 1 2 <| Cert.empty 1,
    Cert.prune 6 5 <| Cert.prune 3 5 <| Cert.prune 7 5 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 10 5 <| Cert.prune 7 3 <| Cert.prune3 3 5 9 <| Cert.prune 10 3 <| Cert.prune 2 10 <| Cert.prune 1 2 <| Cert.prune 1 10 <| Cert.empty 1,
    Cert.prune 6 5 <| Cert.prune 10 5 <| Cert.prune 2 10 <| Cert.prune 7 5 <| Cert.prune 1 2 <| Cert.prune 1 10 <| Cert.empty 1]],
    Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 6 8 <| Cert.prune 9 8 <| Cert.prune 3 9 <| Cert.prune 9 1 <| Cert.branch 9 [
    Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune 5 9 <| Cert.prune 6 9 <| Cert.prune 11 3 <| Cert.prune 1 9 <| Cert.branch 3 [
    Cert.prune 6 3 <| Cert.prune 1 6 <| Cert.prune 2 3 <| Cert.prune 7 3 <| Cert.prune 5 6 <| Cert.prune 10 3 <| Cert.prune 7 1 <| Cert.prune3 5 3 6 <| Cert.empty 5,
    Cert.prune 2 3 <| Cert.prune 7 3 <| Cert.prune 6 3 <| Cert.prune 10 3 <| Cert.prune 7 2 <| Cert.prune3 2 3 9 <| Cert.prune 10 2 <| Cert.prune 1 10 <| Cert.prune 5 10 <| Cert.branch 2 [
    Cert.prune 11 2 <| Cert.prune 1 11 <| Cert.prune 5 11 <| Cert.prune 6 2 <| Cert.fail [2, 3, 8, 9],
    Cert.prune 6 2 <| Cert.prune 1 6 <| Cert.prune 5 6 <| Cert.prune 11 2 <| Cert.prune3 11 2 9 <| Cert.empty 11],
    Cert.prune 10 3 <| Cert.prune 2 3 <| Cert.prune 7 3 <| Cert.prune 1 10 <| Cert.prune 5 10 <| Cert.prune 6 3 <| Cert.prune3 11 3 9 <| Cert.prune 1 11 <| Cert.branch 1 [
    Cert.prune 7 1 <| Cert.prune 2 1 <| Cert.prune 5 7 <| Cert.prune 6 1 <| Cert.prune 2 6 <| Cert.prune 6 2 <| Cert.prune 5 6 <| Cert.prune 11 2 <| Cert.prune3 11 2 9 <| Cert.empty 11,
    Cert.prune 6 1 <| Cert.prune 2 1 <| Cert.prune 5 6 <| Cert.prune 7 1 <| Cert.branch 2 [
    Cert.prune 5 2 <| Cert.prune 7 2 <| Cert.prune 11 2 <| Cert.fail [1, 2, 3, 9],
    Cert.prune 7 2 <| Cert.prune 5 7 <| Cert.prune 11 2 <| Cert.prune3 11 2 9 <| Cert.empty 11]]],
    Cert.prune 2 9 <| Cert.prune 1 9 <| Cert.prune 6 1 <| Cert.prune 5 9 <| Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 10 2 <| Cert.prune 11 1 <| Cert.prune 7 1 <| Cert.prune 5 6 <| Cert.prune 7 5 <| Cert.prune 3 2 <| Cert.prune 3 9 <| Cert.empty 3,
    Cert.prune 5 9 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 11 5 <| Cert.prune 1 9 <| Cert.branch 5 [
    Cert.prune 7 5 <| Cert.prune 6 5 <| Cert.prune 10 5 <| Cert.prune 2 5 <| Cert.branch 6 [
    Cert.prune 3 6 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 7 3 <| Cert.branch 3 [
    Cert.prune 10 3 <| Cert.prune 2 10 <| Cert.prune 11 3 <| Cert.prune 1 11 <| Cert.prune 7 1 <| Cert.prune3 11 1 9 <| Cert.empty 11,
    Cert.prune 2 3 <| Cert.prune 10 2 <| Cert.prune 1 10 <| Cert.prune 11 3 <| Cert.prune3 1 3 9 <| Cert.prune 7 1 <| Cert.prune 2 7 <| Cert.prune 11 1 <| Cert.prune3 9 2 3 <| Cert.empty 9],
    Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 2 <| Cert.prune3 3 6 9 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 2 10 <| Cert.prune3 9 1 3 <| Cert.empty 9,
    Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 1 <| Cert.prune3 3 5 6 <| Cert.empty 3],
    Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 2 6 <| Cert.prune 10 5 <| Cert.prune 7 2 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.branch 2 [
    Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.branch 1 [
    Cert.prune 3 1 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune3 9 1 3 <| Cert.empty 9,
    Cert.prune 3 1 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune3 9 1 3 <| Cert.empty 9],
    Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 1 2 <| Cert.prune 3 2 <| Cert.branch 6 [
    Cert.prune 1 6 <| Cert.prune 7 1 <| Cert.prune 10 1 <| Cert.prune 3 10 <| Cert.prune 11 1 <| Cert.prune3 7 3 5 <| Cert.empty 7,
    Cert.prune 3 6 <| Cert.prune 7 3 <| Cert.prune 10 3 <| Cert.prune 1 10 <| Cert.prune 11 1 <| Cert.prune3 11 1 9 <| Cert.empty 11]],
    Cert.prune 10 5 <| Cert.prune 6 5 <| Cert.prune 2 10 <| Cert.prune 7 5 <| Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.prune 2 6 <| Cert.prune 7 2 <| Cert.prune 1 2 <| Cert.prune 3 2 <| Cert.prune 11 2 <| Cert.prune 1 6 <| Cert.prune 3 1 <| Cert.prune 6 3 <| Cert.empty 6],
    Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune 11 3 <| Cert.prune 11 5 <| Cert.prune 1 11 <| Cert.prune 2 11 <| Cert.prune 2 1 <| Cert.prune 10 2 <| Cert.prune 3 10 <| Cert.prune 5 10 <| Cert.prune 6 3 <| Cert.prune3 6 8 9 <| Cert.prune 2 6 <| Cert.prune 7 2 <| Cert.prune 1 2 <| Cert.prune 6 1 <| Cert.prune 3 6 <| Cert.prune 5 3 <| Cert.prune 7 5 <| Cert.fail [3, 5, 8, 9]],
    Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 6 8 <| Cert.prune 9 8 <| Cert.prune 10 1 <| Cert.prune 6 2 <| Cert.branch 10 [
    Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 5 10 <| Cert.prune3 7 10 12 <| Cert.branch 1 [
    Cert.prune 11 1 <| Cert.prune 2 11 <| Cert.prune 3 2 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 9 1 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 6 7 <| Cert.prune 3 6 <| Cert.prune 9 3 <| Cert.prune 5 9 <| Cert.prune 11 3 <| Cert.fail [2, 3, 8, 9],
    Cert.prune 9 1 <| Cert.prune 6 1 <| Cert.prune 5 9 <| Cert.prune 7 1 <| Cert.prune 11 1 <| Cert.prune 11 5 <| Cert.prune 2 6 <| Cert.prune 3 9 <| Cert.branch 5 [
    Cert.prune 6 5 <| Cert.prune 3 6 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.branch 2 [
    Cert.prune 3 2 <| Cert.prune 9 2 <| Cert.prune 11 2 <| Cert.prune3 9 1 3 <| Cert.empty 9,
    Cert.prune 3 2 <| Cert.prune 9 2 <| Cert.prune 11 2 <| Cert.prune3 9 3 8 <| Cert.empty 9],
    Cert.prune 7 5 <| Cert.prune 3 7 <| Cert.prune 6 3 <| Cert.prune 9 3 <| Cert.prune 2 9 <| Cert.prune 11 2 <| Cert.prune3 9 1 3 <| Cert.empty 9],
    Cert.prune 7 1 <| Cert.prune 9 1 <| Cert.prune 6 1 <| Cert.prune 11 1 <| Cert.prune 3 7 <| Cert.prune 2 6 <| Cert.prune 2 9 <| Cert.prune 3 2 <| Cert.prune 2 3 <| Cert.prune 11 2 <| Cert.prune 5 11 <| Cert.prune 7 2 <| Cert.prune 5 7 <| Cert.prune3 9 1 2 <| Cert.empty 9,
    Cert.prune 9 1 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 11 1 <| Cert.prune 5 6 <| Cert.prune 2 9 <| Cert.prune3 9 0 1 <| Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune 11 9 <| Cert.prune 3 11 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 6 3 <| Cert.prune 2 6 <| Cert.prune 11 2 <| Cert.prune3 11 1 9 <| Cert.empty 11],
    Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 5 10 <| Cert.prune 11 3 <| Cert.prune 9 2 <| Cert.prune3 7 10 12 <| Cert.branch 3 [
    Cert.prune 6 3 <| Cert.prune 9 3 <| Cert.prune 2 3 <| Cert.prune 5 9 <| Cert.prune 7 3 <| Cert.prune 11 5 <| Cert.prune 2 11 <| Cert.prune 1 11 <| Cert.prune 1 2 <| Cert.prune 6 1 <| Cert.prune 5 6 <| Cert.prune 7 5 <| Cert.prune3 2 3 8 <| Cert.prune 1 2 <| Cert.prune 7 1 <| Cert.prune 9 1 <| Cert.prune3 9 0 1 <| Cert.empty 9,
    Cert.prune 2 3 <| Cert.prune 7 3 <| Cert.prune 6 3 <| Cert.prune 9 3 <| Cert.prune 5 7 <| Cert.prune 5 9 <| Cert.prune 11 5 <| Cert.prune 1 11 <| Cert.prune 7 2 <| Cert.prune 1 7 <| Cert.prune3 9 8 11 <| Cert.prune 1 9 <| Cert.prune 2 1 <| Cert.prune 6 1 <| Cert.prune3 9 0 1 <| Cert.empty 9,
    Cert.prune 6 3 <| Cert.prune 9 3 <| Cert.prune 2 3 <| Cert.prune 7 3 <| Cert.prune 5 6 <| Cert.prune 1 2 <| Cert.prune 9 1 <| Cert.prune 5 9 <| Cert.prune3 6 3 8 <| Cert.prune 2 6 <| Cert.prune 1 2 <| Cert.prune 7 2 <| Cert.prune 11 2 <| Cert.prune3 11 3 8 <| Cert.prune 1 11 <| Cert.prune 5 11 <| Cert.prune 7 1 <| Cert.prune3 11 1 9 <| Cert.empty 11],
    Cert.prune 5 10 <| Cert.prune 2 10 <| Cert.prune 7 10 <| Cert.prune 3 10 <| Cert.prune 11 5 <| Cert.prune 2 3 <| Cert.prune 3 2 <| Cert.prune 9 2 <| Cert.branch 5 [
    Cert.prune 9 5 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 6 2 <| Cert.prune 1 6 <| Cert.prune 7 1 <| Cert.prune 11 1 <| Cert.prune 11 9 <| Cert.prune 2 11 <| Cert.prune 3 2 <| Cert.prune 7 2 <| Cert.prune3 11 1 9 <| Cert.empty 11,
    Cert.prune 6 5 <| Cert.prune 2 6 <| Cert.prune 3 2 <| Cert.prune 9 2 <| Cert.prune 1 9 <| Cert.prune 7 2 <| Cert.prune 6 7 <| Cert.empty 6]]],
    Cert.prune 9 4 <| Cert.prune 6 4 <| Cert.prune 8 4 <| Cert.prune 7 4 <| Cert.prune 5 9 <| Cert.prune 3 8 <| Cert.branch 9 [
    Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 1 9 <| Cert.prune 8 1 <| Cert.prune 5 8 <| Cert.prune 3 8 <| Cert.prune 6 8 <| Cert.prune 10 1 <| Cert.prune 2 3 <| Cert.prune3 1 0 9 <| Cert.prune 11 1 <| Cert.prune 2 11 <| Cert.prune 6 1 <| Cert.prune 2 6 <| Cert.branch 1 [
    Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 2 3 <| Cert.empty 2,
    Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 6 8 <| Cert.prune 1 6 <| Cert.empty 1],
    Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 1 9 <| Cert.prune 8 2 <| Cert.prune 5 8 <| Cert.branch 8 [
    Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 6 8 <| Cert.prune 7 3 <| Cert.prune 1 8 <| Cert.prune 6 2 <| Cert.prune3 11 8 9 <| Cert.prune 1 11 <| Cert.prune 3 11 <| Cert.prune 2 11 <| Cert.prune 5 11 <| Cert.prune 10 3 <| Cert.prune 10 1 <| Cert.prune3 1 8 9 <| Cert.empty 1,
    Cert.prune 6 8 <| Cert.prune 2 6 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune3 11 8 9 <| Cert.prune 5 11 <| Cert.branch 2 [
    Cert.prune 7 2 <| Cert.prune 6 2 <| Cert.prune 5 6 <| Cert.prune 11 2 <| Cert.prune 1 6 <| Cert.prune 3 5 <| Cert.prune 7 1 <| Cert.prune 3 7 <| Cert.empty 3,
    Cert.prune 10 2 <| Cert.prune 7 2 <| Cert.prune 11 2 <| Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.prune 5 10 <| Cert.prune3 3 2 8 <| Cert.prune 1 3 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 5 3 <| Cert.prune 5 6 <| Cert.empty 5,
    Cert.prune 7 2 <| Cert.prune 11 2 <| Cert.prune 1 2 <| Cert.prune 3 2 <| Cert.prune 10 2 <| Cert.prune3 3 2 8 <| Cert.prune 5 3 <| Cert.prune 7 5 <| Cert.prune 1 7 <| Cert.prune 6 1 <| Cert.prune 6 3 <| Cert.prune 5 6 <| Cert.prune 10 5 <| Cert.prune3 3 5 8 <| Cert.empty 3],
    Cert.prune 2 8 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 11 1 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.prune 6 7 <| Cert.prune 5 7 <| Cert.prune 10 1 <| Cert.prune 6 2 <| Cert.prune 5 6 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune3 3 5 8 <| Cert.empty 3],
    Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 1 9 <| Cert.prune 2 1 <| Cert.prune 8 3 <| Cert.prune 1 8 <| Cert.branch 8 [
    Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 5 8 <| Cert.prune 6 8 <| Cert.prune 1 2 <| Cert.prune 6 1 <| Cert.prune 5 6 <| Cert.prune3 11 8 9 <| Cert.prune 3 11 <| Cert.prune 2 3 <| Cert.prune 1 2 <| Cert.prune 11 1 <| Cert.prune 5 11 <| Cert.prune 7 5 <| Cert.prune 10 5 <| Cert.prune3 3 5 11 <| Cert.prune 2 3 <| Cert.prune 7 2 <| Cert.prune 10 2 <| Cert.prune 1 2 <| Cert.prune3 8 1 3 <| Cert.empty 8,
    Cert.prune 5 8 <| Cert.prune 2 8 <| Cert.prune 6 8 <| Cert.prune 3 8 <| Cert.prune 2 6 <| Cert.prune 1 2 <| Cert.prune 6 1 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 7 6 <| Cert.prune3 11 8 9 <| Cert.prune 5 11 <| Cert.branch 5 [
    Cert.prune 7 5 <| Cert.prune 10 5 <| Cert.branch 1 [
    Cert.prune 2 1 <| Cert.prune 7 1 <| Cert.prune 10 2 <| Cert.prune 11 1 <| Cert.prune 3 11 <| Cert.prune3 8 2 3 <| Cert.empty 8,
    Cert.prune 2 1 <| Cert.prune 7 2 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune 3 11 <| Cert.prune3 8 1 3 <| Cert.empty 8,
    Cert.prune 2 1 <| Cert.prune 7 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 3 11 <| Cert.prune3 8 1 3 <| Cert.empty 8],
    Cert.prune 10 5 <| Cert.prune 7 5 <| Cert.prune 2 10 <| Cert.prune 1 2 <| Cert.prune 1 10 <| Cert.empty 1],
    Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune 5 8 <| Cert.prune 6 8 <| Cert.prune 6 3 <| Cert.prune 2 6 <| Cert.prune 1 6 <| Cert.prune3 11 8 9 <| Cert.prune 1 11 <| Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune 5 11 <| Cert.prune 1 2 <| Cert.prune 7 1 <| Cert.prune 2 1 <| Cert.prune 10 2 <| Cert.prune 3 10 <| Cert.prune 7 3 <| Cert.prune 6 1 <| Cert.prune 5 6 <| Cert.prune3 8 3 5 <| Cert.empty 8]]]

def test9_22_2 : Cert :=
  Cert.unary 3 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 2 1 <| Cert.prune 7 1 <| Cert.prune 10 0 <| Cert.prune 8 0 <| Cert.prune 9 1 <| Cert.prune 9 0 <| Cert.prune 11 0 <| Cert.prune 6 0 <| Cert.prune 11 1 <| Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 2 9 <| Cert.prune 7 0 <| Cert.prune 10 1 <| Cert.prune 3 1 <| Cert.prune 11 4 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 4 10 <| Cert.prune 10 4 <| Cert.prune 5 10 <| Cert.prune 11 5 <| Cert.prune 2 11 <| Cert.prune 3 2 <| Cert.prune3 7 0 12 <| Cert.prune 4 7 <| Cert.branch 11 [
    Cert.prune 3 11 <| Cert.prune 5 11 <| Cert.prune 10 3 <| Cert.branch 10 [
    Cert.prune 5 10 <| Cert.prune 2 10 <| Cert.prune 6 2 <| Cert.branch 2 [
    Cert.prune 8 2 <| Cert.prune 7 2 <| Cert.prune 5 7 <| Cert.prune 3 2 <| Cert.prune 3 8 <| Cert.prune 9 8 <| Cert.prune 3 9 <| Cert.prune 5 3 <| Cert.prune 6 3 <| Cert.prune 9 5 <| Cert.prune 8 9 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 6 4 <| Cert.prune3 10 2 7 <| Cert.empty 10,
    Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune 7 2 <| Cert.prune 8 3 <| Cert.prune3 3 2 11 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 6 3 <| Cert.prune 9 3 <| Cert.prune3 5 2 3 <| Cert.prune 9 5 <| Cert.prune 8 9 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 6 4 <| Cert.prune3 9 1 8 <| Cert.empty 9],
    Cert.prune 5 10 <| Cert.prune 2 10 <| Cert.prune 3 2 <| Cert.prune 6 2 <| Cert.prune 9 3 <| Cert.prune 8 9 <| Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 7 10 <| Cert.prune 2 8 <| Cert.prune 3 2 <| Cert.prune 7 2 <| Cert.prune 6 2 <| Cert.prune3 9 1 2 <| Cert.empty 9],
    Cert.prune 5 11 <| Cert.prune 3 11 <| Cert.prune 9 5 <| Cert.prune 8 9 <| Cert.prune 10 5 <| Cert.prune 3 8 <| Cert.branch 9 [
    Cert.prune 3 9 <| Cert.prune 8 9 <| Cert.prune 2 8 <| Cert.prune 4 9 <| Cert.prune 7 2 <| Cert.prune 3 8 <| Cert.prune 6 2 <| Cert.prune3 2 1 9 <| Cert.prune 6 2 <| Cert.prune 10 2 <| Cert.prune 3 10 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 6 3 <| Cert.prune3 5 2 9 <| Cert.prune 6 5 <| Cert.prune 4 6 <| Cert.prune 8 4 <| Cert.prune3 11 3 5 <| Cert.empty 11,
    Cert.prune 3 9 <| Cert.prune 4 9 <| Cert.prune 6 4 <| Cert.prune 8 4 <| Cert.prune3 8 9 11 <| Cert.prune 2 8 <| Cert.prune 6 2 <| Cert.prune 5 6 <| Cert.prune 3 2 <| Cert.prune 7 3 <| Cert.prune 3 8 <| Cert.prune 10 2 <| Cert.prune3 8 1 3 <| Cert.empty 8]]

def test9_22_3 : Cert :=
  Cert.unary 3 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 2 <| Cert.prune 7 1 <| Cert.prune 10 0 <| Cert.prune 11 2 <| Cert.prune 8 0 <| Cert.prune 9 2 <| Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune 10 2 <| Cert.prune 5 10 <| Cert.prune 3 10 <| Cert.prune 9 0 <| Cert.prune 9 1 <| Cert.prune 3 8 <| Cert.prune 3 1 <| Cert.prune 6 0 <| Cert.prune 6 1 <| Cert.prune 3 6 <| Cert.prune 11 3 <| Cert.prune 5 11 <| Cert.prune 9 3 <| Cert.prune 8 9 <| Cert.empty 8

def test9_22_4 : Cert :=
  Cert.unary 5 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 2 <| Cert.prune 7 1 <| Cert.prune 10 0 <| Cert.prune 11 2 <| Cert.prune 8 0 <| Cert.prune 9 2 <| Cert.prune 8 2 <| Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 10 2 <| Cert.prune 11 3 <| Cert.prune 5 10 <| Cert.prune 5 11 <| Cert.prune 4 7 <| Cert.prune 4 10 <| Cert.prune 4 11 <| Cert.prune 6 0 <| Cert.prune 6 1 <| Cert.prune 6 3 <| Cert.prune 8 4 <| Cert.prune 9 8 <| Cert.prune 5 9 <| Cert.prune 4 9 <| Cert.prune 6 4 <| Cert.prune3 5 2 3 <| Cert.empty 5

def test9_22_5 : Cert :=
  Cert.unary 5 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 2 <| Cert.prune 8 4 <| Cert.prune 7 1 <| Cert.prune 10 0 <| Cert.prune 11 2 <| Cert.prune 9 2 <| Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 10 2 <| Cert.prune 11 3 <| Cert.prune 8 0 <| Cert.prune 5 10 <| Cert.prune 5 11 <| Cert.prune 8 5 <| Cert.empty 8

def test9_22_6 : Cert :=
  Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 2 <| Cert.prune 6 5 <| Cert.empty 6

def test9_22_7 : Cert :=
  Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 4 <| Cert.prune 9 5 <| Cert.prune 7 1 <| Cert.prune 7 3 <| Cert.empty 7

def test9_22_8 : Cert :=
  Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 4 <| Cert.prune 9 5 <| Cert.prune 10 0 <| Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 11 3 <| Cert.prune 8 0 <| Cert.prune 8 2 <| Cert.empty 8

def test9_22_9 : Cert :=
  Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 9 5 <| Cert.prune 10 0 <| Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 11 3 <| Cert.prune 9 0 <| Cert.prune 9 1 <| Cert.empty 9

def test9_22_10 : Cert :=
  Cert.unary 10 <| Cert.unary 11 <| Cert.prune 10 0 <| Cert.prune 10 2 <| Cert.empty 10

def test9_22_11 : Cert :=
  Cert.unary 11 <| Cert.prune 11 2 <| Cert.prune 11 3 <| Cert.empty 11

def test9_22_12 : Cert :=
  Cert.empty 12

def tests9 : List Cert := .empty 0 :: [test9_22_1, test9_22_2, test9_22_3, test9_22_4, test9_22_5, test9_22_6, test9_22_7, test9_22_8, test9_22_9, test9_22_10, test9_22_11, test9_22_12]

theorem ok9_22 : ∀ i : J, i ≠ 0 → check twelve[9] (diff9 i)
    (tests9.getD i.val (.empty 0)) = true := by decide +kernel

#print axioms ok9_22
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
