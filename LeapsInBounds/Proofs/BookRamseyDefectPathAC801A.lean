module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables68

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac801A : Front :=
  Front.split 4 4608 (Front.split 0 4868 (Front.split 5 1282 (Front.split 6 4358 (Front.split 7 5130 (Front.split 10 164 (Front.split 11 524 (Front.split 1 744 (Front.split 2 3145 (Front.split 3 2438 (Front.split 8 617 (Front.split 9 2323 (Front.surv 0) (Front.close (Cert.unary 9 <| Cert.prune 9 4 <| Cert.prune 9 0 <| Cert.prune 9 1 <| Cert.empty 9))) (Front.close (Cert.unary 9 <| Cert.prune 8 0 <| Cert.prune 9 4 <| Cert.prune 8 3 <| Cert.prune 4 8 <| Cert.empty 4))) (Front.close (Cert.unary 9 <| Cert.prune 8 0 <| Cert.prune 9 4 <| Cert.prune 3 1 <| Cert.prune 3 7 <| Cert.prune 3 10 <| Cert.empty 3))) (Front.close (Cert.unary 9 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 9 4 <| Cert.prune 3 1 <| Cert.prune 3 7 <| Cert.prune 2 6 <| Cert.prune 2 7 <| Cert.empty 2))) (Front.close (Cert.unary 1 <| Cert.unary 9 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 9 4 <| Cert.prune 3 6 <| Cert.prune 3 10 <| Cert.prune 8 4 <| Cert.prune 2 6 <| Cert.prune 9 0 <| Cert.prune 2 7 <| Cert.prune 3 0 <| Cert.prune 1 6 <| Cert.prune 1 7 <| Cert.prune 3 1 <| Cert.prune 9 3 <| Cert.prune 8 1 <| Cert.prune3 8 1 5 <| Cert.empty 8))) (Front.close (Cert.unary 1 <| Cert.unary 9 <| Cert.unary 11 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 9 4 <| Cert.prune 3 6 <| Cert.prune 3 10 <| Cert.prune 11 0 <| Cert.prune 8 4 <| Cert.prune 2 6 <| Cert.prune 9 0 <| Cert.prune 11 4 <| Cert.prune 11 5 <| Cert.prune 1 11 <| Cert.empty 1))) (Front.close (Cert.unary 1 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 10 5 <| Cert.prune 9 4 <| Cert.prune 3 6 <| Cert.prune 11 0 <| Cert.prune 3 7 <| Cert.prune 2 10 <| Cert.prune 2 7 <| Cert.empty 2))) (Front.close (Cert.unary 1 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 10 5 <| Cert.prune 9 4 <| Cert.prune 3 6 <| Cert.prune 7 0 <| Cert.prune 11 0 <| Cert.prune 8 4 <| Cert.prune 2 6 <| Cert.prune 9 0 <| Cert.prune 7 4 <| Cert.prune 7 5 <| Cert.prune 11 4 <| Cert.prune 11 5 <| Cert.prune 3 0 <| Cert.prune 10 0 <| Cert.prune 1 6 <| Cert.prune 11 1 <| Cert.prune 3 11 <| Cert.prune 2 11 <| Cert.prune 2 7 <| Cert.prune 3 2 <| Cert.prune 10 2 <| Cert.prune 9 2 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune3 1 5 10 <| Cert.empty 1))) (Front.close (Cert.unary 1 <| Cert.unary 6 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 10 5 <| Cert.prune 9 4 <| Cert.prune 3 0 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 11 0 <| Cert.prune 8 4 <| Cert.prune 9 0 <| Cert.prune 6 4 <| Cert.prune 6 5 <| Cert.prune 3 6 <| Cert.prune 7 4 <| Cert.prune 7 5 <| Cert.prune 11 4 <| Cert.prune 11 5 <| Cert.prune 10 0 <| Cert.prune 11 1 <| Cert.prune 3 11 <| Cert.prune 2 11 <| Cert.prune 2 3 <| Cert.prune 2 8 <| Cert.prune 6 2 <| Cert.prune 1 6 <| Cert.prune 10 2 <| Cert.prune 3 10 <| Cert.prune 1 8 <| Cert.prune 3 1 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.prune 9 2 <| Cert.prune3 10 2 7 <| Cert.empty 10))) (Front.close (Cert.unary 1 <| Cert.unary 5 <| Cert.unary 6 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 8 0 <| Cert.prune 2 0 <| Cert.prune 9 4 <| Cert.prune 3 0 <| Cert.prune 6 0 <| Cert.prune 7 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 8 4 <| Cert.prune 5 8 <| Cert.prune 9 0 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune 10 5 <| Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 7 10 <| Cert.prune 1 8 <| Cert.prune 7 1 <| Cert.prune 2 8 <| Cert.prune 3 2 <| Cert.prune 5 9 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 9 8 <| Cert.prune 6 8 <| Cert.prune 1 9 <| Cert.prune 6 1 <| Cert.prune 5 1 <| Cert.prune 7 5 <| Cert.prune 11 5 <| Cert.prune 3 1 <| Cert.prune 9 3 <| Cert.prune 2 9 <| Cert.prune3 8 1 5 <| Cert.empty 8,
Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 6 1 <| Cert.prune 9 1 <| Cert.prune 2 9 <| Cert.prune3 6 1 8 <| Cert.prune 5 6 <| Cert.prune3 11 1 8 <| Cert.prune 2 11 <| Cert.prune 3 2 <| Cert.prune 11 3 <| Cert.prune 5 11 <| Cert.prune 7 5 <| Cert.prune3 11 5 9 <| Cert.empty 11]))) (Front.close (Cert.unary 1 <| Cert.unary 5 <| Cert.unary 6 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 9 4 <| Cert.prune 8 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune 3 1 <| Cert.prune 5 9 <| Cert.prune 0 12 <| Cert.prune 8 1 <| Cert.prune 5 10 <| Cert.prune 2 8 <| Cert.prune3 0 4 12 <| Cert.branch 1 [
Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 3 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 5 1 <| Cert.prune 2 1 <| Cert.prune 3 8 <| Cert.prune 2 9 <| Cert.prune 0 6 <| Cert.prune 2 3 <| Cert.prune3 6 1 12 <| Cert.prune 8 6 <| Cert.prune 5 8 <| Cert.prune 7 5 <| Cert.prune 3 8 <| Cert.branch 5 [
Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune3 10 1 5 <| Cert.empty 10,
Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune3 8 1 5 <| Cert.empty 8],
Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 3 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 2 8 <| Cert.prune 5 1 <| Cert.prune 3 9 <| Cert.prune 0 6 <| Cert.prune 2 3 <| Cert.prune 8 2 <| Cert.prune 5 8 <| Cert.branch 8 [
Cert.prune 2 8 <| Cert.prune 0 8 <| Cert.prune 3 8 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 9 0 <| Cert.prune 6 0 <| Cert.prune 0 2 <| Cert.prune 7 0 <| Cert.branch 0 [
Cert.prune 2 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 5 10 <| Cert.prune 11 2 <| Cert.prune 5 11 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 5 <| Cert.prune3 6 1 5 <| Cert.empty 6,
Cert.prune 7 5 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 6 5 <| Cert.prune3 7 1 5 <| Cert.empty 7],
Cert.prune 2 0 <| Cert.prune 11 0 <| Cert.prune 10 0 <| Cert.prune 5 11 <| Cert.prune 10 2 <| Cert.prune 5 10 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 5 <| Cert.prune3 6 1 5 <| Cert.empty 6,
Cert.prune 7 5 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 6 5 <| Cert.prune3 7 1 5 <| Cert.empty 7]],
Cert.prune 0 8 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 9 0 <| Cert.prune 6 0 <| Cert.prune3 6 1 8 <| Cert.prune 5 6 <| Cert.prune3 11 1 8 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.branch 9 [
Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 7 2 <| Cert.prune3 3 6 9 <| Cert.prune 7 3 <| Cert.prune 0 7 <| Cert.prune 5 7 <| Cert.prune3 11 6 9 <| Cert.prune3 10 1 7 <| Cert.branch 0 [
Cert.prune 11 0 <| Cert.prune 10 0 <| Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune 5 11 <| Cert.prune 10 5 <| Cert.fail [1, 2, 3, 8],
Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 2 10 <| Cert.prune 11 2 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 5 10 <| Cert.prune 11 3 <| Cert.prune3 10 3 7 <| Cert.empty 10,
Cert.prune 10 3 <| Cert.prune 5 10 <| Cert.prune 11 3 <| Cert.fail [0, 3, 6, 9]]],
Cert.prune 3 9 <| Cert.prune 10 3 <| Cert.prune 2 9 <| Cert.prune 11 3 <| Cert.prune 7 3 <| Cert.prune3 5 1 3 <| Cert.prune 10 5 <| Cert.prune3 11 8 9 <| Cert.prune 2 11 <| Cert.fail [1, 3, 8, 9]],
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 9 3 <| Cert.prune 2 9 <| Cert.prune 7 3 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune3 5 1 3 <| Cert.prune 10 5 <| Cert.fail [1, 3, 6, 8],
Cert.prune 11 3 <| Cert.prune 10 3 <| Cert.prune 5 11 <| Cert.fail [1, 3, 6, 8]]],
Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 0 8 <| Cert.prune 3 2 <| Cert.prune3 6 1 8 <| Cert.prune 5 6 <| Cert.prune3 11 1 8 <| Cert.branch 5 [
Cert.prune 7 5 <| Cert.prune 10 5 <| Cert.prune 3 7 <| Cert.prune 11 5 <| Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 2 3 <| Cert.prune3 7 1 5 <| Cert.empty 7,
Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune 7 5 <| Cert.prune3 3 1 5 <| Cert.prune 2 3 <| Cert.prune 10 2 <| Cert.prune 0 10 <| Cert.prune 11 2 <| Cert.prune 9 3 <| Cert.prune3 7 5 10 <| Cert.prune 2 7 <| Cert.branch 2 [
Cert.prune 6 2 <| Cert.prune 3 2 <| Cert.prune 7 3 <| Cert.prune 9 2 <| Cert.prune 0 9 <| Cert.fail [1, 2, 3, 8],
Cert.prune 9 2 <| Cert.prune 0 9 <| Cert.prune 6 2 <| Cert.prune3 3 2 8 <| Cert.prune 6 3 <| Cert.prune 0 6 <| Cert.prune 7 0 <| Cert.prune3 12 0 6 <| Cert.empty 12],
Cert.prune 11 5 <| Cert.prune 10 5 <| Cert.prune 3 11 <| Cert.prune 2 3 <| Cert.prune 10 2 <| Cert.prune 0 10 <| Cert.prune 7 5 <| Cert.prune 11 2 <| Cert.prune 0 11 <| Cert.prune3 9 5 11 <| Cert.empty 9]],
Cert.prune 8 1 <| Cert.prune 2 8 <| Cert.prune 0 8 <| Cert.prune 3 8 <| Cert.prune 6 1 <| Cert.prune 5 8 <| Cert.prune 7 1 <| Cert.prune 6 8 <| Cert.prune 9 1 <| Cert.prune 3 6 <| Cert.prune 9 8 <| Cert.prune 7 0 <| Cert.prune 3 9 <| Cert.prune 5 6 <| Cert.prune 11 8 <| Cert.prune 2 0 <| Cert.prune 7 2 <| Cert.prune3 5 1 6 <| Cert.empty 5,
Cert.prune 7 1 <| Cert.prune 3 1 <| Cert.prune 8 1 <| Cert.prune 6 1 <| Cert.prune 9 1 <| Cert.prune 5 1 <| Cert.prune 2 1 <| Cert.prune 3 8 <| Cert.prune 2 3 <| Cert.branch 9 [
Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 8 9 <| Cert.prune 3 9 <| Cert.prune 6 0 <| Cert.prune 2 8 <| Cert.prune 7 0 <| Cert.prune3 5 1 9 <| Cert.branch 0 [
Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 2 3 <| Cert.prune 2 8 <| Cert.empty 2,
Cert.prune 5 8 <| Cert.prune 11 5 <| Cert.prune 2 11 <| Cert.prune 6 8 <| Cert.prune 3 6 <| Cert.prune 3 11 <| Cert.prune 2 3 <| Cert.prune 6 2 <| Cert.prune 5 6 <| Cert.prune 7 5 <| Cert.prune 10 5 <| Cert.prune3 6 1 5 <| Cert.empty 6],
Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune3 11 0 9 <| Cert.prune 2 11 <| Cert.prune 5 11 <| Cert.prune 3 11 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 2 3 <| Cert.prune 2 8 <| Cert.empty 2,
Cert.prune 5 8 <| Cert.prune 6 8 <| Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 7 5 <| Cert.prune 10 2 <| Cert.prune3 5 1 8 <| Cert.empty 5]],
Cert.prune 2 9 <| Cert.prune 8 9 <| Cert.prune 0 8 <| Cert.prune 3 9 <| Cert.prune 2 8 <| Cert.prune 6 0 <| Cert.prune3 3 1 9 <| Cert.prune 8 3 <| Cert.prune 5 8 <| Cert.prune 6 8 <| Cert.prune 0 6 <| Cert.prune 7 5 <| Cert.prune3 5 1 8 <| Cert.empty 5,
Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 8 9 <| Cert.prune 0 9 <| Cert.prune 7 3 <| Cert.prune3 5 1 9 <| Cert.prune 6 5 <| Cert.prune3 3 1 9 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 6 3 <| Cert.prune 0 6 <| Cert.prune 2 6 <| Cert.prune 8 3 <| Cert.prune 5 8 <| Cert.prune 11 5 <| Cert.prune 0 11 <| Cert.prune 7 5 <| Cert.prune 10 5 <| Cert.prune 2 11 <| Cert.prune3 8 1 5 <| Cert.empty 8]]))) (Front.close (Cert.unary 1 <| Cert.unary 5 <| Cert.unary 6 <| Cert.unary 7 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune 9 4 <| Cert.prune 3 1 <| Cert.prune 10 4 <| Cert.prune 11 4 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 0 12 <| Cert.prune 8 1 <| Cert.prune 4 10 <| Cert.prune 4 11 <| Cert.prune 5 10 <| Cert.prune 5 11 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 8 4 <| Cert.prune 7 4 <| Cert.prune 5 6 <| Cert.prune 0 6 <| Cert.prune 2 8 <| Cert.prune3 6 4 12 <| Cert.empty 6,
Cert.prune 7 4 <| Cert.prune 8 4 <| Cert.prune 6 4 <| Cert.prune 5 7 <| Cert.prune 0 7 <| Cert.prune 2 8 <| Cert.prune3 7 4 12 <| Cert.empty 7,
Cert.prune 8 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune3 0 4 12 <| Cert.prune3 6 4 12 <| Cert.branch 1 [
Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 3 1 <| Cert.prune 6 1 <| Cert.prune 5 1 <| Cert.prune 2 1 <| Cert.prune 2 8 <| Cert.prune 2 9 <| Cert.prune 2 3 <| Cert.prune3 5 1 4 <| Cert.prune3 6 1 12 <| Cert.prune 5 6 <| Cert.branch 6 [
Cert.prune 0 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 8 6 <| Cert.prune 7 0 <| Cert.prune3 0 6 12 <| Cert.empty 0,
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 8 6 <| Cert.prune 2 8 <| Cert.prune3 8 1 6 <| Cert.prune 5 8 <| Cert.branch 8 [
Cert.prune 0 8 <| Cert.prune 3 8 <| Cert.prune 7 0 <| Cert.prune 9 0 <| Cert.prune 5 9 <| Cert.prune 11 5 <| Cert.branch 5 [
Cert.prune 10 5 <| Cert.prune 7 5 <| Cert.prune 3 7 <| Cert.prune 2 3 <| Cert.prune 2 7 <| Cert.empty 2,
Cert.prune 10 5 <| Cert.prune 7 5 <| Cert.prune3 3 1 5 <| Cert.prune 2 3 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.prune 10 2 <| Cert.prune 0 10 <| Cert.prune 9 3 <| Cert.prune 11 3 <| Cert.branch 0 [
Cert.prune 2 0 <| Cert.prune 9 0 <| Cert.prune 11 0 <| Cert.fail [0, 4, 6, 8],
Cert.prune 9 0 <| Cert.prune 2 9 <| Cert.prune 11 0 <| Cert.fail [2, 3, 9, 11]]],
Cert.prune 3 8 <| Cert.prune 0 8 <| Cert.prune 7 3 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 9 3 <| Cert.prune 9 2 <| Cert.prune 5 9 <| Cert.prune 11 5 <| Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune3 5 1 3 <| Cert.prune 7 5 <| Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 10 5 <| Cert.prune3 7 1 5 <| Cert.empty 7,
Cert.prune 9 3 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 11 9 <| Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune 5 9 <| Cert.prune3 11 3 9 <| Cert.empty 11,
Cert.prune 9 3 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 5 9 <| Cert.prune 11 5 <| Cert.prune 0 2 <| Cert.prune 2 0 <| Cert.prune 7 0 <| Cert.prune 7 2 <| Cert.prune 5 7 <| Cert.prune 10 5 <| Cert.prune3 7 1 5 <| Cert.empty 7]],
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 8 6 <| Cert.prune 7 3 <| Cert.prune3 3 1 6 <| Cert.prune 9 3 <| Cert.prune 2 3 <| Cert.prune3 7 1 6 <| Cert.prune 5 7 <| Cert.prune 11 5 <| Cert.prune 9 5 <| Cert.prune3 8 1 6 <| Cert.prune 5 8 <| Cert.prune 10 5 <| Cert.prune3 3 1 5 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.branch 7 [
Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 8 2 <| Cert.prune 10 2 <| Cert.prune 0 10 <| Cert.prune3 0 7 12 <| Cert.empty 0,
Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune3 10 5 7 <| Cert.prune 2 10 <| Cert.prune 0 10 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 0 9 <| Cert.prune 11 0 <| Cert.fail [1, 2, 3, 6]]],
Cert.prune 7 1 <| Cert.prune 3 1 <| Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 5 1 <| Cert.prune 2 1 <| Cert.prune 3 9 <| Cert.prune 9 3 <| Cert.prune 2 3 <| Cert.branch 6 [
Cert.prune 0 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 8 0 <| Cert.prune 7 0 <| Cert.prune3 0 6 12 <| Cert.empty 0,
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 0 6 <| Cert.branch 7 [
Cert.prune 0 7 <| Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 5 7 <| Cert.prune 8 0 <| Cert.prune 10 3 <| Cert.prune3 0 7 12 <| Cert.empty 0,
Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 5 7 <| Cert.prune 10 3 <| Cert.prune 9 2 <| Cert.prune 8 2 <| Cert.prune3 10 6 7 <| Cert.prune 2 10 <| Cert.prune3 0 6 7 <| Cert.branch 2 [
Cert.prune 8 2 <| Cert.prune 11 2 <| Cert.prune 3 8 <| Cert.prune 0 2 <| Cert.prune 9 3 <| Cert.prune 11 3 <| Cert.prune 5 8 <| Cert.prune3 5 1 3 <| Cert.empty 5,
Cert.prune 11 2 <| Cert.prune 8 2 <| Cert.prune3 3 1 2 <| Cert.prune 8 3 <| Cert.prune3 0 2 12 <| Cert.branch 3 [
Cert.prune 9 3 <| Cert.prune 11 3 <| Cert.prune 0 3 <| Cert.prune3 5 1 3 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 10 5 <| Cert.prune 0 10 <| Cert.prune 11 0 <| Cert.fail [0, 3, 6, 7],
Cert.prune 9 3 <| Cert.prune 11 3 <| Cert.prune 0 11 <| Cert.prune 5 9 <| Cert.prune3 5 1 9 <| Cert.empty 5]],
Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 5 7 <| Cert.prune 9 3 <| Cert.prune3 3 1 7 <| Cert.prune 8 3 <| Cert.prune 2 3 <| Cert.prune3 10 1 7 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 5 10 <| Cert.prune 8 5 <| Cert.prune 0 8 <| Cert.prune 2 8 <| Cert.prune3 10 3 7 <| Cert.empty 10,
Cert.prune 11 3 <| Cert.prune 10 3 <| Cert.prune 2 3 <| Cert.prune3 5 1 3 <| Cert.prune 11 5 <| Cert.branch 11 [
Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune 10 2 <| Cert.branch 2 [
Cert.prune 8 2 <| Cert.prune 5 8 <| Cert.prune 9 2 <| Cert.prune 0 9 <| Cert.prune 10 0 <| Cert.prune3 9 1 5 <| Cert.empty 9,
Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune3 5 1 2 <| Cert.prune 8 5 <| Cert.prune 0 8 <| Cert.prune3 5 1 8 <| Cert.prune 9 5 <| Cert.prune 0 9 <| Cert.prune 10 0 <| Cert.prune3 11 0 9 <| Cert.empty 11],
Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune 8 2 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 0 2 <| Cert.prune 5 10 <| Cert.prune 9 2 <| Cert.prune3 5 1 10 <| Cert.prune 8 5 <| Cert.prune 0 8 <| Cert.prune 9 0 <| Cert.prune3 9 2 3 <| Cert.empty 9,
Cert.prune 9 2 <| Cert.prune 0 9 <| Cert.prune 5 9 <| Cert.prune 10 2 <| Cert.prune3 5 1 9 <| Cert.empty 5]]],
Cert.prune 5 7 <| Cert.prune 3 7 <| Cert.prune 10 7 <| Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 9 5 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 10 3 <| Cert.prune 8 0 <| Cert.prune3 5 1 7 <| Cert.empty 5],
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 0 6 <| Cert.prune 9 3 <| Cert.prune 7 3 <| Cert.prune3 8 1 6 <| Cert.branch 3 [
Cert.prune 8 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 5 8 <| Cert.prune3 5 1 3 <| Cert.prune 7 5 <| Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 9 5 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 0 2 <| Cert.empty 0,
Cert.prune 8 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 5 8 <| Cert.prune3 5 1 3 <| Cert.prune 7 5 <| Cert.prune 9 5 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune3 9 1 5 <| Cert.empty 9,
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 8 3 <| Cert.prune 2 3 <| Cert.prune 0 2 <| Cert.prune3 5 1 3 <| Cert.prune 8 5 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune3 2 1 3 <| Cert.prune 8 2 <| Cert.prune 0 8 <| Cert.prune 9 8 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 7 0 <| Cert.branch 0 [
Cert.prune 10 0 <| Cert.prune 2 10 <| Cert.prune 7 2 <| Cert.prune 5 7 <| Cert.prune 9 2 <| Cert.prune 11 0 <| Cert.prune3 9 1 5 <| Cert.empty 9,
Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 2 10 <| Cert.prune3 9 0 11 <| Cert.prune 2 9 <| Cert.prune 5 9 <| Cert.prune 7 2 <| Cert.prune3 9 1 5 <| Cert.empty 9]],
Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 9 5 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 7 6 <| Cert.prune 8 0 <| Cert.prune3 5 1 6 <| Cert.empty 5],
Cert.prune 8 1 <| Cert.prune 3 1 <| Cert.prune 6 1 <| Cert.prune 9 1 <| Cert.prune 7 1 <| Cert.prune 5 8 <| Cert.prune 3 8 <| Cert.prune 5 1 <| Cert.prune 2 1 <| Cert.prune 9 8 <| Cert.prune 2 3 <| Cert.branch 8 [
Cert.prune 0 8 <| Cert.prune 2 8 <| Cert.prune 9 8 <| Cert.prune 2 9 <| Cert.prune 7 0 <| Cert.prune 3 9 <| Cert.prune 6 8 <| Cert.prune 0 9 <| Cert.prune3 6 1 8 <| Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 10 3 <| Cert.prune 7 3 <| Cert.prune3 9 6 8 <| Cert.empty 9,
Cert.prune 2 8 <| Cert.prune 0 8 <| Cert.prune 9 8 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 6 8 <| Cert.prune 2 6 <| Cert.prune 3 2 <| Cert.prune 7 0 <| Cert.prune3 6 1 8 <| Cert.prune 0 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 7 0 <| Cert.prune 9 3 <| Cert.prune 5 9 <| Cert.prune 10 5 <| Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 7 5 <| Cert.prune 11 5 <| Cert.prune3 12 0 6 <| Cert.empty 12],
Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 3 1 <| Cert.prune 9 1 <| Cert.prune 6 1 <| Cert.prune 5 1 <| Cert.prune 2 1 <| Cert.prune 2 8 <| Cert.prune 2 3 <| Cert.prune3 5 1 4 <| Cert.branch 7 [
Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 5 7 <| Cert.prune 6 0 <| Cert.prune 8 0 <| Cert.prune3 0 7 12 <| Cert.empty 0,
Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 5 7 <| Cert.branch 8 [
Cert.prune 0 8 <| Cert.prune 9 8 <| Cert.prune 2 9 <| Cert.prune 3 8 <| Cert.prune 3 9 <| Cert.prune 10 3 <| Cert.prune 6 3 <| Cert.prune 5 8 <| Cert.prune 0 9 <| Cert.prune 6 0 <| Cert.branch 0 [
Cert.prune 11 0 <| Cert.prune 10 0 <| Cert.prune 5 10 <| Cert.prune 2 10 <| Cert.prune 6 5 <| Cert.prune 2 6 <| Cert.prune 11 2 <| Cert.prune3 9 1 6 <| Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune 11 3 <| Cert.prune3 9 2 3 <| Cert.empty 9,
Cert.prune 11 0 <| Cert.prune 10 0 <| Cert.branch 3 [
Cert.prune 2 3 <| Cert.prune 11 2 <| Cert.prune 6 2 <| Cert.prune 9 3 <| Cert.prune 5 9 <| Cert.prune 5 11 <| Cert.prune 10 2 <| Cert.prune3 11 0 2 <| Cert.empty 11,
Cert.prune 11 3 <| Cert.prune 9 3 <| Cert.prune 5 9 <| Cert.prune 2 11 <| Cert.prune3 5 1 9 <| Cert.empty 5]],
Cert.prune 2 8 <| Cert.prune 9 8 <| Cert.prune 0 9 <| Cert.prune 3 8 <| Cert.prune 0 8 <| Cert.prune 5 8 <| Cert.prune 6 2 <| Cert.branch 9 [
Cert.prune 5 9 <| Cert.prune 3 9 <| Cert.prune 11 9 <| Cert.prune 6 5 <| Cert.prune 0 6 <| Cert.prune3 3 1 9 <| Cert.prune 6 3 <| Cert.prune 2 6 <| Cert.prune3 3 8 9 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune3 5 1 3 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.fail [1, 3, 8, 9],
Cert.prune 3 9 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 5 9 <| Cert.prune 6 3 <| Cert.prune 2 6 <| Cert.prune 11 5 <| Cert.prune3 5 1 9 <| Cert.empty 5],
Cert.prune 3 8 <| Cert.prune 0 8 <| Cert.prune 2 8 <| Cert.prune 9 8 <| Cert.prune 5 8 <| Cert.prune3 9 1 8 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 5 9 <| Cert.prune 6 5 <| Cert.prune 11 9 <| Cert.prune 0 6 <| Cert.prune 2 0 <| Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune3 8 1 6 <| Cert.empty 8,
Cert.prune 5 8 <| Cert.prune 6 5 <| Cert.prune 10 5 <| Cert.prune 11 5 <| Cert.prune 3 8 <| Cert.prune 0 8 <| Cert.prune 2 8 <| Cert.prune 9 5 <| Cert.prune 0 6 <| Cert.prune3 6 1 8 <| Cert.empty 6],
Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 5 7 <| Cert.prune 9 3 <| Cert.prune 8 3 <| Cert.prune3 3 1 7 <| Cert.prune 6 3 <| Cert.prune3 10 1 7 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 5 10 <| Cert.prune 6 5 <| Cert.prune 0 6 <| Cert.prune 2 6 <| Cert.prune3 10 3 7 <| Cert.empty 10,
Cert.prune 11 3 <| Cert.prune 10 3 <| Cert.prune 2 3 <| Cert.prune3 5 1 3 <| Cert.prune 11 5 <| Cert.branch 11 [
Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune 10 2 <| Cert.branch 10 [
Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune 8 9 <| Cert.prune 0 8 <| Cert.empty 0,
Cert.prune 5 10 <| Cert.prune 0 10 <| Cert.prune 8 5 <| Cert.prune 9 8 <| Cert.prune 5 9 <| Cert.prune 6 5 <| Cert.prune3 9 1 5 <| Cert.empty 9],
Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune 6 2 <| Cert.branch 6 [
Cert.prune 5 6 <| Cert.prune 0 6 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 10 5 <| Cert.prune 8 0 <| Cert.prune 9 8 <| Cert.prune 2 9 <| Cert.prune 0 9 <| Cert.prune 10 0 <| Cert.prune3 12 0 6 <| Cert.empty 12,
Cert.prune 0 6 <| Cert.prune 5 6 <| Cert.prune3 9 1 6 <| Cert.prune 0 9 <| Cert.prune 2 9 <| Cert.prune 0 2 <| Cert.empty 0]]],
Cert.prune 2 7 <| Cert.prune 5 7 <| Cert.prune 10 7 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 9 5 <| Cert.prune 8 5 <| Cert.prune 2 9 <| Cert.prune3 5 1 7 <| Cert.empty 5]]]))

theorem verified801A : pass twelve[8] survivor8Rows
    (allowed twelve[8] sideF[0] sideB[1]) ac801A = true := by decide +kernel

#print axioms verified801A
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
