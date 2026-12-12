module
public import LeapsInBounds.Proofs.BookRamseyDefectPathAC

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192

def test11_1 : Cert :=
  Cert.unary 3 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 11 4 <| Cert.prune 11 5 <| Cert.prune 7 12 <| Cert.prune 0 12 <| Cert.prune 6 12 <| Cert.prune 4 10 <| Cert.prune 4 11 <| Cert.prune 0 6 <| Cert.prune 6 0 <| Cert.branch 4 [
    Cert.prune 8 4 <| Cert.prune 6 4 <| Cert.prune 9 4 <| Cert.prune 7 4 <| Cert.prune 0 6 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.prune3 6 4 12 <| Cert.empty 6,
    Cert.prune 7 4 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 6 4 <| Cert.prune 0 7 <| Cert.prune 5 7 <| Cert.prune 3 5 <| Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.prune3 7 4 12 <| Cert.empty 7,
    Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune3 0 4 12 <| Cert.branch 5 [
    Cert.prune 7 5 <| Cert.prune 9 5 <| Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune 3 5 <| Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune3 7 5 12 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 10 7 <| Cert.prune3 10 5 12 <| Cert.branch 7 [
    Cert.prune 2 7 <| Cert.prune 1 7 <| Cert.prune 10 7 <| Cert.prune 1 10 <| Cert.prune 2 10 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune3 6 7 12 <| Cert.prune 1 6 <| Cert.prune 11 1 <| Cert.prune 0 6 <| Cert.prune 0 1 <| Cert.prune3 10 5 7 <| Cert.prune 0 10 <| Cert.prune 3 10 <| Cert.prune3 12 7 10 <| Cert.empty 12,
    Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 10 7 <| Cert.prune 2 10 <| Cert.prune 1 10 <| Cert.prune 9 2 <| Cert.prune 0 9 <| Cert.prune 8 0 <| Cert.prune3 6 7 12 <| Cert.prune 2 6 <| Cert.prune 11 2 <| Cert.prune 0 6 <| Cert.prune 3 2 <| Cert.prune3 3 5 7 <| Cert.prune3 10 5 7 <| Cert.prune 0 10 <| Cert.prune 1 0 <| Cert.prune 8 0 <| Cert.prune 9 1 <| Cert.prune 11 9 <| Cert.prune 3 11 <| Cert.prune 2 9 <| Cert.prune 8 2 <| Cert.prune 3 10 <| Cert.prune 6 3 <| Cert.prune 1 6 <| Cert.prune3 10 0 1 <| Cert.empty 10],
    Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 3 5 <| Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune3 3 4 5 <| Cert.prune 2 3 <| Cert.prune3 6 4 5 <| Cert.prune 3 6 <| Cert.prune 7 3 <| Cert.prune 2 3 <| Cert.prune 9 3 <| Cert.prune3 8 4 5 <| Cert.prune 3 8 <| Cert.prune 2 3 <| Cert.branch 3 [
    Cert.prune 2 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 9 2 <| Cert.prune 0 9 <| Cert.prune 1 0 <| Cert.prune 1 2 <| Cert.prune3 2 3 5 <| Cert.prune 1 2 <| Cert.prune 10 2 <| Cert.branch 9 [
    Cert.prune 1 9 <| Cert.prune 11 9 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 2 11 <| Cert.prune 8 0 <| Cert.branch 8 [
    Cert.prune 1 8 <| Cert.prune 0 1 <| Cert.prune 2 8 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune3 9 0 1 <| Cert.empty 9,
    Cert.prune 2 8 <| Cert.prune 6 8 <| Cert.prune 1 8 <| Cert.prune 2 6 <| Cert.prune 7 2 <| Cert.prune 0 7 <| Cert.prune 1 2 <| Cert.prune3 10 3 7 <| Cert.empty 10],
    Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune 6 2 <| Cert.prune 1 6 <| Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune 11 2 <| Cert.prune 11 9 <| Cert.prune 1 11 <| Cert.prune 0 2 <| Cert.prune 0 11 <| Cert.prune3 8 5 6 <| Cert.empty 8],
    Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 1 3 <| Cert.prune 1 2 <| Cert.prune3 2 3 5 <| Cert.prune 1 2 <| Cert.prune 11 2 <| Cert.prune 9 11 <| Cert.prune 2 9 <| Cert.prune 1 2 <| Cert.prune 7 2 <| Cert.prune 10 2 <| Cert.branch 2 [
    Cert.prune 1 2 <| Cert.prune 6 2 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 8 2 <| Cert.prune 9 1 <| Cert.prune 0 9 <| Cert.prune 11 9 <| Cert.prune 0 11 <| Cert.prune 1 11 <| Cert.prune3 8 5 6 <| Cert.empty 8,
    Cert.prune 8 2 <| Cert.prune 1 8 <| Cert.prune 0 8 <| Cert.prune 9 2 <| Cert.prune 0 9 <| Cert.prune 11 9 <| Cert.prune 6 2 <| Cert.prune 0 11 <| Cert.prune 1 9 <| Cert.prune 1 11 <| Cert.prune3 6 5 8 <| Cert.empty 6]],
    Cert.prune 7 5 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 6 5 <| Cert.prune 3 5 <| Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune 3 8 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune3 3 4 5 <| Cert.prune 8 3 <| Cert.prune 2 3 <| Cert.branch 8 [
    Cert.prune 0 8 <| Cert.prune 2 8 <| Cert.prune 1 8 <| Cert.prune 9 0 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 6 0 <| Cert.prune 6 9 <| Cert.prune 1 6 <| Cert.prune 9 6 <| Cert.prune 1 9 <| Cert.prune 11 9 <| Cert.prune 0 9 <| Cert.prune 6 0 <| Cert.empty 6,
    Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.prune 0 8 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 6 1 <| Cert.branch 9 [
    Cert.prune 1 9 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune 0 1 <| Cert.prune 6 0 <| Cert.prune 3 6 <| Cert.prune 6 1 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 11 9 <| Cert.prune 3 11 <| Cert.prune 2 6 <| Cert.prune 2 11 <| Cert.prune 7 0 <| Cert.prune 7 1 <| Cert.prune3 9 0 1 <| Cert.empty 9,
    Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 6 9 <| Cert.prune 1 6 <| Cert.prune 11 9 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 1 <| Cert.prune 1 11 <| Cert.prune 10 1 <| Cert.prune3 2 1 9 <| Cert.prune 3 2 <| Cert.prune 10 3 <| Cert.prune 0 10 <| Cert.prune 7 10 <| Cert.prune 2 7 <| Cert.prune 11 2 <| Cert.prune 3 2 <| Cert.prune3 11 2 9 <| Cert.empty 11,
    Cert.prune 2 9 <| Cert.prune 1 9 <| Cert.prune 2 1 <| Cert.empty 2],
    Cert.prune 2 8 <| Cert.prune 1 8 <| Cert.prune 0 8 <| Cert.prune 6 2 <| Cert.prune 9 2 <| Cert.prune 0 9 <| Cert.prune 6 0 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 9 6 <| Cert.prune 2 9 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 1 2 <| Cert.prune 7 2 <| Cert.prune 3 2 <| Cert.prune 1 9 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 11 9 <| Cert.prune 1 11 <| Cert.prune 10 3 <| Cert.prune3 3 8 9 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune 10 1 <| Cert.prune 11 3 <| Cert.prune 0 11 <| Cert.prune3 11 0 1 <| Cert.empty 11],
    Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 3 5 <| Cert.prune 3 9 <| Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.branch 6 [
    Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 0 <| Cert.prune 8 0 <| Cert.prune 2 8 <| Cert.prune3 0 6 12 <| Cert.empty 0,
    Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 2 3 <| Cert.branch 3 [
    Cert.prune 2 3 <| Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 2 9 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 1 2 <| Cert.prune3 9 3 5 <| Cert.empty 9,
    Cert.prune 2 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 9 2 <| Cert.prune 11 2 <| Cert.prune 1 2 <| Cert.prune3 2 3 5 <| Cert.prune 1 2 <| Cert.prune 10 2 <| Cert.branch 2 [
    Cert.prune 7 2 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 8 2 <| Cert.prune3 10 3 7 <| Cert.empty 10,
    Cert.prune 8 2 <| Cert.prune 0 8 <| Cert.prune 1 8 <| Cert.prune 9 2 <| Cert.prune 0 9 <| Cert.prune 11 9 <| Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 7 2 <| Cert.prune3 11 2 9 <| Cert.empty 11],
    Cert.prune 2 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 8 <| Cert.prune 2 9 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 11 2 <| Cert.prune 1 2 <| Cert.prune3 10 3 5 <| Cert.empty 10,
    Cert.prune 2 3 <| Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 9 <| Cert.prune 7 2 <| Cert.prune 11 2 <| Cert.prune 1 2 <| Cert.prune3 9 3 5 <| Cert.empty 9,
    Cert.prune 2 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 9 2 <| Cert.prune 10 2 <| Cert.prune 1 2 <| Cert.prune3 2 3 5 <| Cert.prune 1 2 <| Cert.prune 11 2 <| Cert.branch 2 [
    Cert.prune 7 2 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 8 2 <| Cert.prune3 10 2 7 <| Cert.empty 10,
    Cert.prune 8 2 <| Cert.prune 0 8 <| Cert.prune 1 8 <| Cert.prune 7 2 <| Cert.prune3 9 2 3 <| Cert.prune 0 9 <| Cert.prune 1 9 <| Cert.fail [2, 3, 8, 9]],
    Cert.prune 2 3 <| Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 8 <| Cert.prune 2 9 <| Cert.prune 8 2 <| Cert.prune 10 2 <| Cert.prune 1 2 <| Cert.prune3 11 3 5 <| Cert.empty 11],
    Cert.prune 2 6 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.branch 3 [
    Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 2 9 <| Cert.prune 1 3 <| Cert.prune3 9 3 5 <| Cert.empty 9,
    Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 1 3 <| Cert.prune 1 9 <| Cert.prune3 2 3 5 <| Cert.prune 10 2 <| Cert.prune 1 2 <| Cert.branch 10 [
    Cert.prune 1 10 <| Cert.prune 0 10 <| Cert.prune 7 1 <| Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 11 1 <| Cert.prune 11 2 <| Cert.prune 0 11 <| Cert.prune 9 11 <| Cert.prune 0 9 <| Cert.prune 8 0 <| Cert.prune3 10 3 7 <| Cert.empty 10,
    Cert.prune 0 10 <| Cert.prune 1 10 <| Cert.prune 7 10 <| Cert.prune 1 7 <| Cert.prune3 7 3 10 <| Cert.empty 7],
    Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 1 3 <| Cert.prune 1 8 <| Cert.prune3 9 3 5 <| Cert.empty 9,
    Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 2 9 <| Cert.prune 1 3 <| Cert.prune 2 8 <| Cert.prune3 9 3 5 <| Cert.empty 9,
    Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 1 3 <| Cert.prune 1 9 <| Cert.prune3 9 3 6 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 1 9 <| Cert.prune 10 2 <| Cert.prune 1 0 <| Cert.prune3 2 3 5 <| Cert.prune 11 2 <| Cert.branch 2 [
    Cert.prune 7 2 <| Cert.prune 1 7 <| Cert.prune 8 2 <| Cert.prune 0 7 <| Cert.prune 10 1 <| Cert.prune 0 10 <| Cert.prune3 10 2 7 <| Cert.empty 10,
    Cert.prune 8 2 <| Cert.prune 7 2 <| Cert.prune 0 8 <| Cert.prune 1 2 <| Cert.fail [2, 3, 6, 8]],
    Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 1 3 <| Cert.prune 2 9 <| Cert.prune 1 8 <| Cert.prune3 11 3 5 <| Cert.empty 11],
    Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 9 3 <| Cert.prune 1 9 <| Cert.prune3 3 5 6 <| Cert.empty 3],
    Cert.prune 7 5 <| Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 3 5 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 8 6 <| Cert.prune 0 6 <| Cert.prune 3 9 <| Cert.branch 7 [
    Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 3 7 <| Cert.prune 10 7 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 6 8 <| Cert.prune 0 6 <| Cert.empty 0,
    Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 10 7 <| Cert.prune 0 7 <| Cert.prune 1 10 <| Cert.prune3 10 5 7 <| Cert.prune 0 10 <| Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 6 3 <| Cert.prune 8 6 <| Cert.prune 3 8 <| Cert.prune 9 3 <| Cert.prune 2 3 <| Cert.prune 11 3 <| Cert.prune 1 8 <| Cert.prune 11 1 <| Cert.prune 9 11 <| Cert.prune 0 9 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 6 8 <| Cert.prune 0 6 <| Cert.empty 0,
    Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 10 7 <| Cert.prune 0 7 <| Cert.prune 2 10 <| Cert.prune3 10 5 7 <| Cert.prune 0 10 <| Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune 6 3 <| Cert.prune 8 6 <| Cert.prune 3 8 <| Cert.prune 9 3 <| Cert.prune 2 3 <| Cert.prune 11 3 <| Cert.prune 2 9 <| Cert.prune 11 2 <| Cert.prune 1 11 <| Cert.prune 6 2 <| Cert.prune 8 2 <| Cert.prune 0 11 <| Cert.prune3 9 3 5 <| Cert.empty 9,
    Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 10 7 <| Cert.prune 0 7 <| Cert.prune 3 10 <| Cert.prune 9 3 <| Cert.prune 1 9 <| Cert.prune 2 3 <| Cert.prune3 3 5 7 <| Cert.empty 3],
    Cert.prune 8 5 <| Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 9 5 <| Cert.prune 3 5 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 0 6 <| Cert.prune3 3 4 5 <| Cert.prune 2 3 <| Cert.prune3 8 4 5 <| Cert.prune 3 8 <| Cert.prune3 0 4 5 <| Cert.branch 8 [
    Cert.prune 0 8 <| Cert.prune 2 8 <| Cert.prune 1 8 <| Cert.prune 9 8 <| Cert.prune 7 0 <| Cert.prune 6 0 <| Cert.prune3 9 5 8 <| Cert.empty 9,
    Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.prune 9 8 <| Cert.prune 0 8 <| Cert.prune 1 9 <| Cert.prune 6 1 <| Cert.prune3 9 5 8 <| Cert.empty 9,
    Cert.prune 2 8 <| Cert.prune 1 8 <| Cert.prune 9 8 <| Cert.prune 0 8 <| Cert.prune 2 9 <| Cert.prune 6 2 <| Cert.prune3 9 5 8 <| Cert.empty 9]],
    Cert.prune 9 4 <| Cert.prune 8 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 5 9 <| Cert.prune 3 5 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.prune3 0 4 12 <| Cert.branch 5 [
    Cert.prune 7 5 <| Cert.prune 8 5 <| Cert.prune 6 5 <| Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.prune 3 5 <| Cert.prune 0 8 <| Cert.prune 1 2 <| Cert.prune 2 1 <| Cert.prune3 7 5 12 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 10 7 <| Cert.prune3 10 5 12 <| Cert.branch 7 [
    Cert.prune 2 7 <| Cert.prune 1 7 <| Cert.prune 10 7 <| Cert.prune 1 10 <| Cert.prune 11 1 <| Cert.prune 11 2 <| Cert.prune 0 11 <| Cert.prune 3 11 <| Cert.prune 8 11 <| Cert.prune 0 8 <| Cert.prune 9 0 <| Cert.prune 6 8 <| Cert.prune 3 6 <| Cert.prune 2 3 <| Cert.prune 9 2 <| Cert.prune 1 9 <| Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 2 8 <| Cert.empty 2,
    Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 10 7 <| Cert.prune 2 10 <| Cert.prune 11 1 <| Cert.prune 11 2 <| Cert.prune 0 11 <| Cert.prune 3 11 <| Cert.prune 8 11 <| Cert.prune 0 8 <| Cert.prune 9 0 <| Cert.prune 6 8 <| Cert.prune 3 6 <| Cert.prune 10 0 <| Cert.prune 3 10 <| Cert.empty 3],
    Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 8 5 <| Cert.prune 3 5 <| Cert.branch 6 [
    Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 8 6 <| Cert.prune 7 0 <| Cert.prune 9 0 <| Cert.prune 2 8 <| Cert.prune 2 9 <| Cert.prune3 0 6 12 <| Cert.empty 0,
    Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 8 6 <| Cert.prune 0 6 <| Cert.prune 1 8 <| Cert.prune 2 3 <| Cert.prune3 8 5 6 <| Cert.prune 3 8 <| Cert.prune 0 8 <| Cert.prune 2 8 <| Cert.prune 7 3 <| Cert.prune 9 3 <| Cert.prune 1 8 <| Cert.prune 2 9 <| Cert.branch 3 [
    Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 9 2 <| Cert.prune 11 2 <| Cert.prune3 2 3 5 <| Cert.prune 7 2 <| Cert.prune 1 7 <| Cert.prune 10 2 <| Cert.prune 0 2 <| Cert.prune3 10 3 7 <| Cert.empty 10,
    Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 10 2 <| Cert.prune3 2 3 5 <| Cert.prune 11 2 <| Cert.branch 2 [
    Cert.prune 7 2 <| Cert.prune 1 7 <| Cert.prune 9 2 <| Cert.prune 0 2 <| Cert.prune3 10 2 7 <| Cert.empty 10,
    Cert.prune 9 2 <| Cert.prune 1 9 <| Cert.prune 7 2 <| Cert.prune 0 2 <| Cert.prune3 11 3 9 <| Cert.empty 11]],
    Cert.prune 2 6 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 8 6 <| Cert.prune 0 6 <| Cert.prune 2 8 <| Cert.prune3 3 5 6 <| Cert.prune 7 3 <| Cert.prune 9 3 <| Cert.prune 2 3 <| Cert.prune3 8 5 6 <| Cert.prune 0 8 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 9 0 <| Cert.branch 3 [
    Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 11 2 <| Cert.prune3 2 3 5 <| Cert.prune 10 2 <| Cert.branch 2 [
    Cert.prune 7 2 <| Cert.prune 1 7 <| Cert.prune 9 2 <| Cert.prune 0 7 <| Cert.prune 1 9 <| Cert.prune3 10 3 7 <| Cert.empty 10,
    Cert.prune 9 2 <| Cert.prune 1 9 <| Cert.prune 7 2 <| Cert.prune3 11 2 9 <| Cert.prune 0 11 <| Cert.prune 1 0 <| Cert.prune 7 0 <| Cert.prune 10 0 <| Cert.prune 7 10 <| Cert.empty 7],
    Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 10 2 <| Cert.prune3 2 3 5 <| Cert.prune 11 2 <| Cert.branch 2 [
    Cert.prune 7 2 <| Cert.prune 1 7 <| Cert.prune 9 2 <| Cert.prune 11 9 <| Cert.prune 0 11 <| Cert.prune 1 0 <| Cert.prune 10 0 <| Cert.prune3 10 2 7 <| Cert.empty 10,
    Cert.prune 9 2 <| Cert.prune 1 9 <| Cert.prune 7 2 <| Cert.prune3 11 3 9 <| Cert.empty 11]],
    Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 8 6 <| Cert.prune 0 6 <| Cert.prune 1 8 <| Cert.prune3 3 5 6 <| Cert.empty 3],
    Cert.prune 7 5 <| Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune 3 5 <| Cert.prune 8 6 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.branch 7 [
    Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 3 7 <| Cert.prune 10 7 <| Cert.prune 9 0 <| Cert.prune 6 0 <| Cert.prune 8 6 <| Cert.prune 0 8 <| Cert.prune 1 0 <| Cert.prune 11 0 <| Cert.prune 6 0 <| Cert.prune 2 6 <| Cert.prune 1 6 <| Cert.prune 8 6 <| Cert.prune 3 8 <| Cert.prune 2 3 <| Cert.empty 2,
    Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 10 7 <| Cert.prune 0 7 <| Cert.prune 1 10 <| Cert.prune3 10 5 7 <| Cert.prune 0 10 <| Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 11 3 <| Cert.prune3 12 7 10 <| Cert.empty 12,
    Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 10 7 <| Cert.prune 0 7 <| Cert.prune 2 10 <| Cert.prune3 10 5 7 <| Cert.prune 0 10 <| Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune 11 3 <| Cert.prune3 12 7 10 <| Cert.empty 12,
    Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 10 7 <| Cert.prune 0 7 <| Cert.prune 3 10 <| Cert.prune 8 3 <| Cert.prune 6 8 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 2 3 <| Cert.prune 1 2 <| Cert.prune3 10 5 7 <| Cert.empty 10]]]

theorem ok11_1 :
    check twelve[11] (allowed twelve[11] sideE[0] sideD[1]) test11_1 = true := by
  decide +kernel

#print axioms ok11_1
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
