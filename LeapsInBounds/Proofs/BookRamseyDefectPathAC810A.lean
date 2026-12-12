module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables68

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac810A : Front :=
  Front.close (Cert.unary 1 <| Cert.unary 3 <| Cert.unary 5 <| Cert.unary 6 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 5 6 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 0 12 <| Cert.prune 7 12 <| Cert.prune 4 6 <| Cert.prune 10 5 <| Cert.prune 4 10 <| Cert.prune 11 5 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 0 7 <| Cert.prune 7 0 <| Cert.branch 4 [
Cert.prune 8 4 <| Cert.prune 7 4 <| Cert.prune 9 4 <| Cert.prune 0 7 <| Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune3 7 4 12 <| Cert.empty 7,
Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 7 4 <| Cert.prune3 0 4 12 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 0 6 <| Cert.prune 3 6 <| Cert.prune 1 6 <| Cert.prune 10 6 <| Cert.prune 8 0 <| Cert.prune 7 0 <| Cert.prune3 0 6 12 <| Cert.empty 0,
Cert.prune 0 6 <| Cert.prune 2 6 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 2 0 <| Cert.prune 10 6 <| Cert.prune 8 0 <| Cert.prune 7 0 <| Cert.prune 10 2 <| Cert.prune 5 10 <| Cert.prune 1 3 <| Cert.prune 3 1 <| Cert.prune3 2 6 12 <| Cert.empty 2,
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 1 6 <| Cert.prune 10 6 <| Cert.prune 0 6 <| Cert.prune3 10 6 12 <| Cert.prune 3 10 <| Cert.prune 5 10 <| Cert.prune 11 3 <| Cert.prune3 0 6 12 <| Cert.prune3 2 6 12 <| Cert.prune3 1 6 12 <| Cert.branch 3 [
Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.prune 1 3 <| Cert.prune 5 3 <| Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 2 1 <| Cert.prune3 5 3 4 <| Cert.prune3 1 3 6 <| Cert.prune 10 1 <| Cert.branch 10 [
Cert.prune 0 10 <| Cert.prune 2 10 <| Cert.prune 11 0 <| Cert.prune 2 0 <| Cert.prune 1 2 <| Cert.prune 7 0 <| Cert.prune 9 2 <| Cert.prune 5 9 <| Cert.prune 11 5 <| Cert.prune 1 11 <| Cert.prune 8 1 <| Cert.prune 2 1 <| Cert.prune 2 11 <| Cert.empty 2,
Cert.prune 2 10 <| Cert.prune 0 10 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 7 2 <| Cert.prune 1 2 <| Cert.prune 11 0 <| Cert.prune 9 11 <| Cert.prune 2 9 <| Cert.prune 1 2 <| Cert.prune 9 1 <| Cert.prune 0 9 <| Cert.prune 11 9 <| Cert.prune 5 9 <| Cert.prune 7 0 <| Cert.prune 8 0 <| Cert.prune 8 2 <| Cert.prune3 1 2 6 <| Cert.empty 1],
Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 1 3 <| Cert.prune 5 3 <| Cert.prune 1 7 <| Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 9 1 <| Cert.prune 2 1 <| Cert.prune3 1 3 6 <| Cert.prune 10 1 <| Cert.prune 2 1 <| Cert.branch 10 [
Cert.prune 0 10 <| Cert.prune 2 10 <| Cert.prune 11 0 <| Cert.prune 8 2 <| Cert.prune 2 0 <| Cert.prune 7 2 <| Cert.prune 5 7 <| Cert.prune 1 2 <| Cert.prune 8 1 <| Cert.prune 9 7 <| Cert.prune 8 5 <| Cert.prune 0 8 <| Cert.prune 9 0 <| Cert.prune 2 0 <| Cert.prune 1 2 <| Cert.prune 11 1 <| Cert.prune 5 11 <| Cert.prune 9 1 <| Cert.fail [1, 3, 8, 9],
Cert.prune 2 10 <| Cert.prune 0 10 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 1 2 <| Cert.prune 7 2 <| Cert.prune 11 0 <| Cert.prune 11 1 <| Cert.prune 5 11 <| Cert.prune 8 5 <| Cert.prune 9 11 <| Cert.prune3 1 6 10 <| Cert.empty 1],
Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.prune 1 3 <| Cert.prune 5 3 <| Cert.prune 10 1 <| Cert.prune 2 1 <| Cert.prune 7 2 <| Cert.prune 0 2 <| Cert.prune3 5 3 4 <| Cert.prune 7 5 <| Cert.branch 10 [
Cert.prune 0 10 <| Cert.prune 11 0 <| Cert.prune 2 10 <| Cert.prune 7 0 <| Cert.prune 2 0 <| Cert.prune 1 2 <| Cert.branch 0 [
Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.prune 1 2 <| Cert.empty 1,
Cert.prune 9 0 <| Cert.prune 2 0 <| Cert.prune 8 0 <| Cert.prune 1 2 <| Cert.branch 7 [
Cert.prune 1 7 <| Cert.prune 11 1 <| Cert.prune 5 11 <| Cert.prune 2 7 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.branch 1 [
Cert.prune 2 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.fail [0, 2, 9, 11],
Cert.prune 2 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.fail [1, 2, 3, 9]],
Cert.prune 1 7 <| Cert.prune 2 1 <| Cert.prune 8 2 <| Cert.prune 9 1 <| Cert.prune 11 2 <| Cert.prune 5 11 <| Cert.prune3 5 1 3 <| Cert.empty 5]],
Cert.prune 2 10 <| Cert.prune 0 10 <| Cert.prune 11 2 <| Cert.prune 7 2 <| Cert.prune3 2 6 10 <| Cert.empty 2]],
Cert.prune 2 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 10 6 <| Cert.prune 8 0 <| Cert.prune 7 0 <| Cert.prune 2 1 <| Cert.prune3 0 6 12 <| Cert.empty 0,
Cert.prune 2 6 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 10 6 <| Cert.prune3 10 6 12 <| Cert.prune 2 10 <| Cert.prune3 1 6 12 <| Cert.prune3 3 6 12 <| Cert.branch 10 [
Cert.prune 0 10 <| Cert.prune 5 10 <| Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.branch 0 [
Cert.prune 7 0 <| Cert.prune 9 0 <| Cert.prune 11 0 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune3 7 0 12 <| Cert.empty 7,
Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 11 0 <| Cert.prune 2 0 <| Cert.prune 7 0 <| Cert.prune 8 2 <| Cert.branch 2 [
Cert.prune 11 2 <| Cert.prune 7 2 <| Cert.prune 1 11 <| Cert.prune 3 1 <| Cert.prune 9 2 <| Cert.prune 11 3 <| Cert.prune 5 11 <| Cert.prune 9 5 <| Cert.prune 1 9 <| Cert.empty 1,
Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune 1 3 <| Cert.prune 1 9 <| Cert.empty 1,
Cert.prune 7 2 <| Cert.prune 11 2 <| Cert.prune 9 2 <| Cert.prune 1 2 <| Cert.prune 3 1 <| Cert.prune3 1 0 2 <| Cert.prune 3 1 <| Cert.branch 7 [
Cert.prune 3 7 <| Cert.prune 1 3 <| Cert.prune 1 7 <| Cert.empty 1,
Cert.prune 5 7 <| Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune3 8 7 12 <| Cert.prune 5 8 <| Cert.branch 5 [
Cert.prune 9 5 <| Cert.prune 11 5 <| Cert.branch 8 [
Cert.prune 1 8 <| Cert.prune 3 1 <| Cert.prune 9 1 <| Cert.prune 11 1 <| Cert.prune 9 11 <| Cert.empty 9,
Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.branch 1 [
Cert.prune 3 1 <| Cert.prune 9 1 <| Cert.prune 11 1 <| Cert.prune3 9 2 3 <| Cert.empty 9,
Cert.prune 3 1 <| Cert.prune 9 1 <| Cert.prune 11 1 <| Cert.prune3 11 1 2 <| Cert.empty 11]],
Cert.prune 9 5 <| Cert.prune 1 9 <| Cert.prune 3 1 <| Cert.prune 3 9 <| Cert.empty 3],
Cert.prune 1 7 <| Cert.prune 3 1 <| Cert.prune 8 1 <| Cert.prune 5 8 <| Cert.prune 9 1 <| Cert.prune 11 3 <| Cert.prune 5 3 <| Cert.prune3 9 1 2 <| Cert.empty 9]],
Cert.prune 11 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 2 0 <| Cert.prune 7 0 <| Cert.prune 9 2 <| Cert.branch 2 [
Cert.prune 7 2 <| Cert.prune 11 2 <| Cert.prune 8 2 <| Cert.prune 1 7 <| Cert.prune 3 1 <| Cert.prune 1 11 <| Cert.prune 3 1 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 8 7 <| Cert.prune 1 8 <| Cert.prune 3 1 <| Cert.prune 3 8 <| Cert.empty 3,
Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune 11 2 <| Cert.prune 1 2 <| Cert.prune 1 7 <| Cert.prune 3 1 <| Cert.prune3 1 0 2 <| Cert.prune 3 1 <| Cert.branch 1 [
Cert.prune 3 1 <| Cert.prune 7 1 <| Cert.prune 5 7 <| Cert.prune 8 1 <| Cert.prune 9 3 <| Cert.prune 11 3 <| Cert.prune 5 3 <| Cert.prune3 8 3 5 <| Cert.empty 8,
Cert.prune 3 1 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 8 9 <| Cert.empty 8,
Cert.prune 3 1 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 8 3 <| Cert.prune 9 1 <| Cert.prune 11 1 <| Cert.prune 5 9 <| Cert.prune3 9 5 8 <| Cert.empty 9],
Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune 11 2 <| Cert.prune 1 2 <| Cert.prune 3 1 <| Cert.prune3 1 0 2 <| Cert.prune 3 1 <| Cert.branch 7 [
Cert.prune 3 7 <| Cert.prune 1 3 <| Cert.prune 1 7 <| Cert.empty 1,
Cert.prune 5 7 <| Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.branch 1 [
Cert.prune 3 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 5 9 <| Cert.prune 11 3 <| Cert.prune3 9 3 5 <| Cert.empty 9,
Cert.prune 3 1 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 5 9 <| Cert.prune 11 3 <| Cert.prune3 9 2 3 <| Cert.empty 9,
Cert.prune 3 1 <| Cert.prune 8 3 <| Cert.prune 9 1 <| Cert.prune 5 9 <| Cert.prune 11 1 <| Cert.fail [3, 5, 8, 9]],
Cert.prune 1 7 <| Cert.prune 3 1 <| Cert.prune 8 1 <| Cert.prune 5 8 <| Cert.prune 9 3 <| Cert.prune 11 3 <| Cert.prune 5 3 <| Cert.fail [1, 2, 3, 9]]],
Cert.prune 9 0 <| Cert.prune 11 0 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 7 0 <| Cert.prune 11 2 <| Cert.branch 2 [
Cert.prune 7 2 <| Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune 1 3 <| Cert.prune 1 9 <| Cert.empty 1,
Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 1 2 <| Cert.prune 1 7 <| Cert.prune 3 1 <| Cert.prune 9 1 <| Cert.prune 5 9 <| Cert.prune 11 5 <| Cert.prune3 1 0 2 <| Cert.prune 3 1 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 5 7 <| Cert.prune 9 8 <| Cert.prune 1 9 <| Cert.prune 3 1 <| Cert.prune 11 1 <| Cert.prune3 9 1 5 <| Cert.empty 9,
Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 1 2 <| Cert.prune 3 1 <| Cert.prune3 1 0 2 <| Cert.prune 3 1 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.branch 1 [
Cert.prune 3 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 5 9 <| Cert.prune 11 3 <| Cert.prune3 8 1 2 <| Cert.empty 8,
Cert.prune 3 1 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 5 9 <| Cert.prune 11 3 <| Cert.prune3 9 3 7 <| Cert.empty 9,
Cert.prune 3 1 <| Cert.prune 8 3 <| Cert.prune 9 1 <| Cert.prune 8 9 <| Cert.empty 8]]],
Cert.prune 1 10 <| Cert.prune 0 10 <| Cert.prune 5 10 <| Cert.prune 7 1 <| Cert.prune 11 1 <| Cert.prune 3 1 <| Cert.prune 2 1 <| Cert.prune3 1 6 10 <| Cert.empty 1,
Cert.prune 3 10 <| Cert.prune 0 10 <| Cert.prune 5 10 <| Cert.prune 7 3 <| Cert.prune 1 3 <| Cert.prune 11 3 <| Cert.prune3 3 6 10 <| Cert.empty 3,
Cert.prune 5 10 <| Cert.prune 0 10 <| Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.prune 11 5 <| Cert.prune3 5 6 10 <| Cert.empty 5],
Cert.prune 2 6 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 10 6 <| Cert.prune3 10 6 12 <| Cert.prune 1 10 <| Cert.prune 11 1 <| Cert.prune3 0 6 12 <| Cert.branch 1 [
Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 7 1 <| Cert.prune 3 1 <| Cert.prune 2 1 <| Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 2 8 <| Cert.prune3 10 1 6 <| Cert.prune 2 10 <| Cert.prune 11 2 <| Cert.prune 3 10 <| Cert.prune3 5 1 6 <| Cert.prune3 0 1 6 <| Cert.branch 10 [
Cert.prune 0 10 <| Cert.prune 11 0 <| Cert.prune 7 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 5 10 <| Cert.branch 11 [
Cert.prune 3 11 <| Cert.prune 5 11 <| Cert.prune 9 11 <| Cert.prune 5 9 <| Cert.branch 5 [
Cert.prune 7 5 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 8 5 <| Cert.branch 2 [
Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune3 9 3 5 <| Cert.empty 9,
Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.fail [0, 2, 9, 11]],
Cert.prune 8 5 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 7 5 <| Cert.prune3 9 5 8 <| Cert.prune 2 9 <| Cert.prune 3 2 <| Cert.prune 7 2 <| Cert.fail [0, 2, 9, 11]],
Cert.prune 3 11 <| Cert.prune 5 11 <| Cert.prune 9 5 <| Cert.prune 2 9 <| Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune3 5 9 11 <| Cert.prune 7 5 <| Cert.prune 3 7 <| Cert.prune 8 3 <| Cert.fail [0, 2, 9, 11]],
Cert.prune 5 10 <| Cert.prune 11 5 <| Cert.prune 7 5 <| Cert.prune 8 7 <| Cert.prune 5 8 <| Cert.empty 5],
Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 3 1 <| Cert.prune 2 1 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 9 3 <| Cert.prune 9 2 <| Cert.prune3 10 1 6 <| Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune3 5 1 6 <| Cert.prune3 0 1 6 <| Cert.branch 10 [
Cert.prune 0 10 <| Cert.prune 11 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 2 9 <| Cert.prune 2 0 <| Cert.prune 8 2 <| Cert.prune 3 2 <| Cert.prune 7 0 <| Cert.prune 7 2 <| Cert.prune 5 10 <| Cert.prune3 3 1 2 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 8 3 <| Cert.prune 5 8 <| Cert.branch 3 [
Cert.prune 9 3 <| Cert.prune 5 9 <| Cert.prune 11 3 <| Cert.prune3 9 2 3 <| Cert.empty 9,
Cert.prune 9 3 <| Cert.prune 5 9 <| Cert.prune 11 3 <| Cert.prune3 9 2 3 <| Cert.empty 9],
Cert.prune 5 10 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 11 5 <| Cert.prune 3 9 <| Cert.prune 7 5 <| Cert.prune 0 10 <| Cert.prune 7 3 <| Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 11 0 <| Cert.prune 11 2 <| Cert.prune 3 11 <| Cert.prune 8 3 <| Cert.prune 0 8 <| Cert.prune 2 8 <| Cert.prune3 5 1 3 <| Cert.empty 5],
Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 7 1 <| Cert.prune 3 1 <| Cert.prune 2 1 <| Cert.prune 2 8 <| Cert.prune 9 2 <| Cert.prune3 10 1 6 <| Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune3 0 1 6 <| Cert.prune 10 0 <| Cert.prune 5 10 <| Cert.prune 11 5 <| Cert.prune3 5 6 10 <| Cert.empty 5]],
Cert.prune 9 4 <| Cert.prune 8 4 <| Cert.prune 7 4 <| Cert.prune 5 9 <| Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune3 0 4 12 <| Cert.branch 5 [
Cert.prune 7 5 <| Cert.prune 8 5 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune 3 5 <| Cert.branch 7 [
Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 8 7 <| Cert.prune 6 0 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 3 1 <| Cert.prune 1 3 <| Cert.prune 2 1 <| Cert.prune3 0 7 12 <| Cert.empty 0,
Cert.prune 2 7 <| Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune 8 7 <| Cert.prune 1 8 <| Cert.prune 0 7 <| Cert.prune3 8 5 7 <| Cert.prune 0 8 <| Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune 6 3 <| Cert.prune 9 3 <| Cert.prune 1 3 <| Cert.prune 9 0 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.branch 1 [
Cert.prune 6 1 <| Cert.prune 2 6 <| Cert.prune 9 1 <| Cert.prune 0 6 <| Cert.prune 2 9 <| Cert.prune3 10 3 6 <| Cert.empty 10,
Cert.prune 9 1 <| Cert.prune 2 9 <| Cert.prune 6 1 <| Cert.prune3 11 1 9 <| Cert.empty 11],
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.branch 1 [
Cert.prune 6 1 <| Cert.prune 2 6 <| Cert.prune 9 1 <| Cert.prune 11 9 <| Cert.prune 0 11 <| Cert.prune 2 0 <| Cert.prune 10 0 <| Cert.prune3 6 1 3 <| Cert.empty 6,
Cert.prune 9 1 <| Cert.prune 2 9 <| Cert.prune 6 1 <| Cert.prune3 11 3 9 <| Cert.empty 11]],
Cert.prune 2 7 <| Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune 8 7 <| Cert.prune 0 7 <| Cert.prune 2 8 <| Cert.prune 1 3 <| Cert.prune 3 1 <| Cert.prune3 8 5 7 <| Cert.prune 0 8 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 6 3 <| Cert.prune 9 3 <| Cert.prune 2 8 <| Cert.prune 1 9 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 6 1 <| Cert.prune 2 6 <| Cert.prune 9 1 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune 0 6 <| Cert.prune3 10 3 6 <| Cert.empty 10,
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.branch 1 [
Cert.prune 6 1 <| Cert.prune 2 6 <| Cert.prune 9 1 <| Cert.prune 0 6 <| Cert.prune3 10 1 6 <| Cert.empty 10,
Cert.prune 9 1 <| Cert.prune 2 9 <| Cert.prune 6 1 <| Cert.prune 0 9 <| Cert.prune3 11 3 9 <| Cert.empty 11]],
Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 8 7 <| Cert.prune 0 7 <| Cert.prune 2 8 <| Cert.prune3 3 5 7 <| Cert.empty 3],
Cert.prune 10 5 <| Cert.prune 8 5 <| Cert.prune 7 5 <| Cert.prune 2 8 <| Cert.prune 11 5 <| Cert.prune 3 5 <| Cert.prune 1 8 <| Cert.prune 3 10 <| Cert.prune 0 8 <| Cert.branch 10 [
Cert.prune 2 10 <| Cert.prune 1 10 <| Cert.prune 0 10 <| Cert.prune 6 10 <| Cert.prune 1 2 <| Cert.prune 11 1 <| Cert.prune 3 1 <| Cert.prune 6 1 <| Cert.prune 11 2 <| Cert.prune 3 11 <| Cert.prune 8 11 <| Cert.prune 0 8 <| Cert.prune 9 0 <| Cert.prune 7 8 <| Cert.prune 3 7 <| Cert.prune 8 3 <| Cert.prune 1 8 <| Cert.prune 2 1 <| Cert.prune 9 2 <| Cert.prune 7 1 <| Cert.prune3 9 1 3 <| Cert.empty 9,
Cert.prune 2 10 <| Cert.prune 1 10 <| Cert.prune 0 10 <| Cert.prune 6 10 <| Cert.prune 1 6 <| Cert.prune 11 1 <| Cert.prune 0 2 <| Cert.prune 6 0 <| Cert.prune 3 6 <| Cert.prune 11 0 <| Cert.prune 8 11 <| Cert.prune 3 8 <| Cert.prune 11 2 <| Cert.prune 3 11 <| Cert.prune 7 3 <| Cert.prune 9 3 <| Cert.prune 1 7 <| Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.empty 2,
Cert.prune 1 10 <| Cert.prune 0 10 <| Cert.prune 6 10 <| Cert.prune 2 6 <| Cert.prune 11 2 <| Cert.prune 11 1 <| Cert.prune 3 11 <| Cert.prune 0 11 <| Cert.prune 8 0 <| Cert.prune 3 8 <| Cert.empty 3],
Cert.prune 10 5 <| Cert.prune 7 5 <| Cert.prune 8 5 <| Cert.prune 11 5 <| Cert.prune 3 5 <| Cert.prune 3 10 <| Cert.prune 8 7 <| Cert.prune 2 7 <| Cert.branch 10 [
Cert.prune 2 10 <| Cert.prune 0 10 <| Cert.prune 1 10 <| Cert.prune 6 10 <| Cert.prune 0 6 <| Cert.prune3 6 10 12 <| Cert.empty 6,
Cert.prune 1 10 <| Cert.prune 2 10 <| Cert.prune 0 10 <| Cert.prune 6 10 <| Cert.prune 1 6 <| Cert.prune 11 1 <| Cert.prune3 3 5 10 <| Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune 1 3 <| Cert.prune 8 1 <| Cert.prune 7 8 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 9 1 <| Cert.prune 2 9 <| Cert.prune 0 9 <| Cert.prune 11 0 <| Cert.prune 11 2 <| Cert.prune 3 11 <| Cert.prune 6 3 <| Cert.prune3 6 5 10 <| Cert.empty 6,
Cert.prune 2 10 <| Cert.prune 1 10 <| Cert.prune 0 10 <| Cert.prune 6 10 <| Cert.prune 2 6 <| Cert.prune3 6 5 10 <| Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 9 0 <| Cert.prune 11 3 <| Cert.prune 7 0 <| Cert.prune 8 7 <| Cert.prune 0 8 <| Cert.prune 7 0 <| Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 8 7 <| Cert.prune 3 8 <| Cert.prune 1 3 <| Cert.empty 1],
Cert.prune 11 5 <| Cert.prune 8 5 <| Cert.prune 7 5 <| Cert.prune 2 8 <| Cert.prune 10 5 <| Cert.prune 3 5 <| Cert.prune 1 8 <| Cert.prune 3 11 <| Cert.prune 0 8 <| Cert.branch 11 [
Cert.prune 2 11 <| Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 1 2 <| Cert.prune 6 1 <| Cert.prune 10 1 <| Cert.prune 3 1 <| Cert.prune 10 2 <| Cert.prune 3 10 <| Cert.prune 8 3 <| Cert.prune 0 8 <| Cert.prune 9 0 <| Cert.prune 6 0 <| Cert.prune 2 8 <| Cert.prune 1 2 <| Cert.prune 7 1 <| Cert.prune 3 7 <| Cert.prune 9 2 <| Cert.prune 8 1 <| Cert.prune3 10 1 6 <| Cert.empty 10,
Cert.prune 2 11 <| Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 6 2 <| Cert.prune 10 2 <| Cert.prune 0 2 <| Cert.prune 10 0 <| Cert.prune 3 10 <| Cert.prune 6 3 <| Cert.prune 1 6 <| Cert.prune 8 3 <| Cert.prune 0 8 <| Cert.prune 9 0 <| Cert.prune 2 8 <| Cert.prune 0 2 <| Cert.empty 0,
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune 10 1 <| Cert.prune3 9 5 11 <| Cert.prune3 3 5 11 <| Cert.branch 10 [
Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 6 2 <| Cert.prune 6 3 <| Cert.prune 1 6 <| Cert.prune 0 6 <| Cert.prune 8 3 <| Cert.prune 0 8 <| Cert.prune 9 0 <| Cert.prune 2 8 <| Cert.prune 7 8 <| Cert.prune 8 2 <| Cert.prune 1 8 <| Cert.prune 7 1 <| Cert.prune 3 7 <| Cert.prune 9 2 <| Cert.fail [1, 3, 8, 9],
Cert.prune 3 10 <| Cert.prune 0 10 <| Cert.prune 8 0 <| Cert.prune 3 8 <| Cert.empty 3,
Cert.prune 0 10 <| Cert.prune 2 10 <| Cert.prune 2 0 <| Cert.empty 2]],
Cert.prune 11 5 <| Cert.prune 7 5 <| Cert.prune 8 5 <| Cert.prune 10 5 <| Cert.prune 3 5 <| Cert.prune 3 11 <| Cert.prune 8 7 <| Cert.prune 2 7 <| Cert.branch 11 [
Cert.prune 2 11 <| Cert.prune 0 11 <| Cert.prune 1 11 <| Cert.prune3 9 5 11 <| Cert.prune 3 9 <| Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune 0 9 <| Cert.prune 8 9 <| Cert.prune 7 8 <| Cert.prune 1 2 <| Cert.prune3 8 9 11 <| Cert.prune 1 8 <| Cert.prune 2 1 <| Cert.prune 7 2 <| Cert.prune 7 8 <| Cert.prune 0 7 <| Cert.prune 3 7 <| Cert.prune 6 0 <| Cert.prune 10 0 <| Cert.prune 2 7 <| Cert.prune 6 2 <| Cert.prune 1 2 <| Cert.prune 10 1 <| Cert.prune 8 0 <| Cert.prune3 12 0 7 <| Cert.empty 12,
Cert.prune 1 11 <| Cert.prune 2 11 <| Cert.prune 0 11 <| Cert.prune 10 1 <| Cert.prune3 3 5 11 <| Cert.prune 6 3 <| Cert.prune 7 3 <| Cert.prune 8 7 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 1 3 <| Cert.prune 10 2 <| Cert.prune3 1 5 11 <| Cert.empty 1,
Cert.prune 2 11 <| Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune3 9 5 11 <| Cert.prune 3 9 <| Cert.prune 0 9 <| Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 8 7 <| Cert.prune 8 9 <| Cert.prune 1 8 <| Cert.prune 0 8 <| Cert.prune 10 0 <| Cert.prune 7 0 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 8 0 <| Cert.prune 7 8 <| Cert.empty 7]]])

theorem verified810A : pass twelve[8] survivor8Rows
    (allowed twelve[8] sideF[1] sideB[0]) ac810A = true := by decide +kernel

#print axioms verified810A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
