module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac422RLRL : Front :=
  Front.split 4 578 (Front.split 5 1288 (Front.split 6 4372 (Front.split 7 5132 (Front.split 10 161 (Front.split 11 522 (Front.split 2 457 (Front.split 3 2724 (Front.split 8 614 (Front.split 9 2329 (Front.surv 9) (Front.close (Cert.unary 9 <| Cert.prune 9 4 <| Cert.prune 9 0 <| Cert.prune 9 3 <| Cert.empty 9))) (Front.close (Cert.unary 8 <| Cert.unary 9 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 8 0 <| Cert.prune 8 3 <| Cert.empty 8))) (Front.close (Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.prune 3 2 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 3 7 <| Cert.prune 3 10 <| Cert.empty 3))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.prune 3 11 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 2 6 <| Cert.prune 2 7 <| Cert.prune 3 6 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 2 10 <| Cert.prune 8 2 <| Cert.prune 2 11 <| Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune3 5 1 3 <| Cert.empty 5))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 11 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 11 1 <| Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 2 7 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 3 10 <| Cert.prune 3 11 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 2 3 <| Cert.prune 2 10 <| Cert.prune 11 2 <| Cert.prune3 8 3 5 <| Cert.empty 8))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 10 5 <| Cert.prune 10 0 <| Cert.empty 10))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 10 5 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 11 1 <| Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 7 0 <| Cert.prune 7 1 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 7 4 <| Cert.prune 7 5 <| Cert.empty 7))) (Front.split 6 4376 (Front.split 7 5132 (Front.split 10 161 (Front.split 11 522 (Front.split 2 905 (Front.split 3 2276 (Front.split 8 614 (Front.split 9 2325 (Front.surv 10) (Front.close (Cert.unary 9 <| Cert.prune 9 4 <| Cert.prune 9 0 <| Cert.prune 9 2 <| Cert.empty 9))) (Front.close (Cert.unary 8 <| Cert.unary 9 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 8 0 <| Cert.prune 8 3 <| Cert.empty 8))) (Front.close (Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.prune 3 2 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 3 7 <| Cert.prune 3 10 <| Cert.empty 3))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.prune 3 11 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 2 6 <| Cert.prune 2 10 <| Cert.prune 2 11 <| Cert.empty 2))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 11 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 11 1 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 3 7 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 2 10 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 2 7 <| Cert.prune 3 10 <| Cert.prune 11 0 <| Cert.prune 11 4 <| Cert.prune 11 5 <| Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune3 9 1 6 <| Cert.prune 2 9 <| Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune3 9 0 2 <| Cert.empty 9))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 10 5 <| Cert.prune 10 0 <| Cert.empty 10))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 10 5 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 11 1 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 0 <| Cert.prune 7 1 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 7 4 <| Cert.prune 7 5 <| Cert.empty 7))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 10 5 <| Cert.prune 6 4 <| Cert.prune 8 5 <| Cert.prune 9 4 <| Cert.prune 11 1 <| Cert.prune 7 0 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 1 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 2 3 <| Cert.empty 2)))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 6 4 <| Cert.prune 9 4 <| Cert.prune 10 0 <| Cert.prune 11 1 <| Cert.prune 8 0 <| Cert.prune 7 0 <| Cert.prune 7 1 <| Cert.prune 9 0 <| Cert.prune 8 4 <| Cert.prune 2 0 <| Cert.prune 5 9 <| Cert.prune 7 4 <| Cert.prune 9 1 <| Cert.prune 8 1 <| Cert.prune 6 0 <| Cert.prune 6 1 <| Cert.prune 10 1 <| Cert.prune 10 4 <| Cert.prune 11 0 <| Cert.prune 11 4 <| Cert.prune 2 9 <| Cert.prune 5 10 <| Cert.prune 3 8 <| Cert.branch 9 [
Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune 10 2 <| Cert.prune3 6 1 9 <| Cert.prune 5 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 2 <| Cert.prune 10 5 <| Cert.prune 3 10 <| Cert.prune 11 3 <| Cert.prune3 2 0 9 <| Cert.prune 11 2 <| Cert.prune 5 11 <| Cert.prune 8 2 <| Cert.prune3 5 1 11 <| Cert.prune 7 5 <| Cert.prune 3 7 <| Cert.prune 8 3 <| Cert.fail [0, 2, 3, 8],
Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune3 6 1 9 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 10 5 <| Cert.prune3 5 1 9 <| Cert.prune 7 5 <| Cert.prune3 2 1 9 <| Cert.prune3 3 1 9 <| Cert.branch 5 [
Cert.prune 8 5 <| Cert.prune 11 5 <| Cert.prune 3 5 <| Cert.branch 7 [
Cert.prune 3 7 <| Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune 10 3 <| Cert.prune 2 10 <| Cert.prune 11 2 <| Cert.prune3 7 0 3 <| Cert.empty 7,
Cert.prune 2 7 <| Cert.prune 8 2 <| Cert.prune 10 2 <| Cert.prune 3 10 <| Cert.prune 11 2 <| Cert.prune3 7 3 5 <| Cert.empty 7],
Cert.prune 8 5 <| Cert.prune 11 5 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune3 7 5 11 <| Cert.prune 2 7 <| Cert.prune 3 2 <| Cert.prune 10 2 <| Cert.prune3 7 0 3 <| Cert.empty 7]]))) (Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 10 0 <| Cert.prune 11 1 <| Cert.prune 8 0 <| Cert.prune 9 1 <| Cert.prune 4 1 <| Cert.prune 7 0 <| Cert.prune 6 0 <| Cert.prune 7 1 <| Cert.prune 6 1 <| Cert.prune 2 0 <| Cert.prune 8 1 <| Cert.prune 9 0 <| Cert.prune 10 1 <| Cert.prune 11 0 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 5 11 <| Cert.prune 2 9 <| Cert.prune 11 4 <| Cert.branch 11 [
Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune 5 11 <| Cert.prune 10 2 <| Cert.prune 9 2 <| Cert.branch 10 [
Cert.prune 3 10 <| Cert.prune 5 10 <| Cert.prune 4 10 <| Cert.branch 9 [
Cert.prune 2 9 <| Cert.prune 4 9 <| Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune 8 2 <| Cert.prune 6 4 <| Cert.prune 3 8 <| Cert.prune3 2 0 9 <| Cert.empty 2,
Cert.prune 4 9 <| Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune 2 9 <| Cert.prune 6 4 <| Cert.prune 8 9 <| Cert.prune3 2 1 9 <| Cert.prune 8 2 <| Cert.prune 3 8 <| Cert.prune 7 3 <| Cert.prune 6 3 <| Cert.prune 4 8 <| Cert.prune 7 4 <| Cert.prune 5 7 <| Cert.prune3 8 3 5 <| Cert.empty 8,
Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune 4 9 <| Cert.prune 8 2 <| Cert.prune 3 8 <| Cert.prune3 2 0 9 <| Cert.empty 2,
Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune 2 9 <| Cert.prune 4 9 <| Cert.prune 8 9 <| Cert.prune3 8 9 11 <| Cert.prune 5 8 <| Cert.prune3 7 9 10 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 3 5 <| Cert.prune 7 5 <| Cert.prune 6 3 <| Cert.prune3 3 5 9 <| Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune 4 8 <| Cert.prune 7 3 <| Cert.prune3 4 1 8 <| Cert.empty 4,
Cert.prune 7 5 <| Cert.prune 6 5 <| Cert.prune 4 7 <| Cert.prune 2 7 <| Cert.prune 3 5 <| Cert.prune 6 4 <| Cert.prune 8 4 <| Cert.prune3 3 0 7 <| Cert.empty 3]],
Cert.prune 3 10 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 7 10 <| Cert.prune 8 4 <| Cert.prune 3 8 <| Cert.prune 7 3 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 9 4 <| Cert.prune 5 9 <| Cert.prune3 6 1 4 <| Cert.prune 5 6 <| Cert.prune 3 5 <| Cert.prune 6 3 <| Cert.prune 2 6 <| Cert.prune 7 2 <| Cert.prune 5 7 <| Cert.prune 8 5 <| Cert.branch 2 [
Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune3 9 2 5 <| Cert.empty 9,
Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune3 9 0 2 <| Cert.empty 9],
Cert.prune 6 4 <| Cert.prune 9 4 <| Cert.prune 5 9 <| Cert.prune 3 5 <| Cert.prune 9 3 <| Cert.prune 2 9 <| Cert.prune3 2 1 9 <| Cert.prune 8 2 <| Cert.prune 3 2 <| Cert.prune 6 3 <| Cert.prune 7 2 <| Cert.prune 5 7 <| Cert.prune3 8 3 5 <| Cert.empty 8],
Cert.prune 5 10 <| Cert.prune 3 10 <| Cert.prune 7 10 <| Cert.prune 4 10 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 9 5 <| Cert.prune 4 9 <| Cert.prune 8 5 <| Cert.prune 6 4 <| Cert.prune3 7 5 10 <| Cert.prune 2 7 <| Cert.branch 4 [
Cert.prune 8 4 <| Cert.prune 2 8 <| Cert.prune 3 2 <| Cert.prune 3 8 <| Cert.empty 3,
Cert.prune 7 4 <| Cert.prune 8 4 <| Cert.prune 3 7 <| Cert.prune3 8 1 4 <| Cert.empty 8],
Cert.prune 8 5 <| Cert.prune 6 5 <| Cert.prune 9 5 <| Cert.prune 4 8 <| Cert.prune 4 9 <| Cert.prune 6 4 <| Cert.prune 3 6 <| Cert.prune 2 3 <| Cert.prune 2 6 <| Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune3 9 1 2 <| Cert.empty 9,
Cert.prune 6 5 <| Cert.prune 9 5 <| Cert.prune 8 5 <| Cert.prune 4 9 <| Cert.prune3 2 0 5 <| Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune3 10 5 9 <| Cert.empty 10]],
Cert.prune 3 11 <| Cert.prune 2 11 <| Cert.prune 5 11 <| Cert.prune 10 3 <| Cert.branch 10 [
Cert.prune 2 10 <| Cert.prune 5 10 <| Cert.prune 4 10 <| Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune3 7 0 10 <| Cert.prune 2 7 <| Cert.prune 6 2 <| Cert.prune 8 2 <| Cert.prune 3 7 <| Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune 5 3 <| Cert.prune3 9 3 11 <| Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 6 4 <| Cert.prune 8 6 <| Cert.prune 5 8 <| Cert.prune 4 8 <| Cert.prune 7 4 <| Cert.prune3 8 1 4 <| Cert.empty 8,
Cert.prune 4 10 <| Cert.prune 2 10 <| Cert.prune 5 10 <| Cert.prune 7 10 <| Cert.prune 8 4 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 9 4 <| Cert.prune 3 9 <| Cert.prune3 6 1 4 <| Cert.prune 5 6 <| Cert.branch 6 [
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 7 3 <| Cert.branch 3 [
Cert.prune 9 3 <| Cert.prune 2 3 <| Cert.prune 5 3 <| Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune 7 2 <| Cert.prune 5 7 <| Cert.prune 8 2 <| Cert.prune3 8 3 5 <| Cert.empty 8,
Cert.prune 8 3 <| Cert.prune 2 3 <| Cert.prune 5 3 <| Cert.prune 9 3 <| Cert.prune 2 9 <| Cert.prune 7 2 <| Cert.prune 5 7 <| Cert.prune 9 2 <| Cert.prune3 9 3 5 <| Cert.empty 9],
Cert.prune 2 6 <| Cert.prune 9 2 <| Cert.prune 3 2 <| Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune 8 9 <| Cert.prune 3 8 <| Cert.prune 5 8 <| Cert.prune 7 3 <| Cert.prune3 9 2 3 <| Cert.empty 9],
Cert.prune 9 4 <| Cert.prune 6 4 <| Cert.prune 5 9 <| Cert.branch 9 [
Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.branch 2 [
Cert.prune 8 2 <| Cert.prune 3 2 <| Cert.prune 5 8 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.branch 3 [
Cert.prune 5 3 <| Cert.prune 6 3 <| Cert.prune 7 3 <| Cert.prune3 8 3 5 <| Cert.empty 8,
Cert.prune 5 3 <| Cert.prune 6 3 <| Cert.prune 7 3 <| Cert.prune3 8 3 5 <| Cert.empty 8],
Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune 3 8 <| Cert.empty 3,
Cert.prune 6 2 <| Cert.prune 3 2 <| Cert.prune 5 6 <| Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.branch 3 [
Cert.prune 5 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune3 6 3 5 <| Cert.empty 6,
Cert.prune 5 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune3 6 3 5 <| Cert.empty 6]],
Cert.prune 2 9 <| Cert.prune 3 2 <| Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune 8 6 <| Cert.prune 3 8 <| Cert.prune 5 8 <| Cert.prune 7 3 <| Cert.prune3 9 1 3 <| Cert.empty 9]],
Cert.prune 5 10 <| Cert.prune 2 10 <| Cert.prune 7 10 <| Cert.prune 4 10 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune3 7 5 10 <| Cert.prune 2 7 <| Cert.prune3 3 5 10 <| Cert.branch 7 [
Cert.prune 3 7 <| Cert.prune 4 7 <| Cert.prune 2 3 <| Cert.prune 6 2 <| Cert.prune 4 6 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune3 8 1 4 <| Cert.empty 8,
Cert.prune 3 7 <| Cert.prune 4 7 <| Cert.prune3 6 1 7 <| Cert.prune 4 6 <| Cert.branch 4 [
Cert.prune 9 4 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 2 3 <| Cert.empty 2,
Cert.prune 8 4 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 9 4 <| Cert.prune3 9 8 11 <| Cert.prune 2 9 <| Cert.prune 3 2 <| Cert.prune 6 2 <| Cert.prune3 6 3 5 <| Cert.empty 6]],
Cert.prune 8 5 <| Cert.prune 6 5 <| Cert.prune 4 8 <| Cert.prune 9 5 <| Cert.prune 7 4 <| Cert.prune3 3 1 5 <| Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune 6 2 <| Cert.prune 4 6 <| Cert.prune 9 4 <| Cert.prune 2 9 <| Cert.empty 2,
Cert.prune 9 5 <| Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune 4 9 <| Cert.prune 3 9 <| Cert.prune3 3 0 5 <| Cert.prune 9 3 <| Cert.prune 2 9 <| Cert.prune3 7 5 10 <| Cert.prune 2 7 <| Cert.branch 2 [
Cert.prune 8 2 <| Cert.prune 3 2 <| Cert.prune 4 8 <| Cert.prune 6 2 <| Cert.prune3 4 1 8 <| Cert.empty 4,
Cert.prune 6 2 <| Cert.prune 3 2 <| Cert.prune 4 6 <| Cert.prune 8 2 <| Cert.prune3 4 1 6 <| Cert.prune 7 4 <| Cert.prune 3 7 <| Cert.prune 8 3 <| Cert.prune3 9 2 3 <| Cert.empty 9]]],
Cert.prune 5 11 <| Cert.prune 3 11 <| Cert.prune 2 11 <| Cert.prune 9 5 <| Cert.prune 10 5 <| Cert.prune 3 2 <| Cert.prune3 4 1 11 <| Cert.prune3 5 1 11 <| Cert.prune 8 5 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune3 4 1 5 <| Cert.prune 7 4 <| Cert.prune 10 7 <| Cert.prune3 3 5 11 <| Cert.branch 7 [
Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 8 3 <| Cert.prune3 2 0 7 <| Cert.prune 10 2 <| Cert.prune 3 10 <| Cert.prune3 6 1 7 <| Cert.prune 4 6 <| Cert.branch 3 [
Cert.prune 9 3 <| Cert.prune 4 9 <| Cert.prune 6 3 <| Cert.prune 2 6 <| Cert.prune 8 2 <| Cert.prune3 6 3 5 <| Cert.empty 6,
Cert.prune 6 3 <| Cert.prune 2 3 <| Cert.prune 9 3 <| Cert.prune3 2 0 3 <| Cert.prune 8 2 <| Cert.prune 4 8 <| Cert.prune 9 2 <| Cert.fail [0, 2, 3, 8]],
Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 4 6 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 4 9 <| Cert.prune 8 4 <| Cert.prune 2 8 <| Cert.prune 9 2 <| Cert.prune 10 2 <| Cert.prune 3 10 <| Cert.fail [0, 2, 3, 8]],
Cert.prune 7 5 <| Cert.prune 6 5 <| Cert.prune 4 7 <| Cert.prune 9 4 <| Cert.prune 2 9 <| Cert.prune 3 2 <| Cert.prune 3 9 <| Cert.prune 6 3 <| Cert.prune 8 2 <| Cert.prune 10 3 <| Cert.prune 4 8 <| Cert.prune 7 2 <| Cert.prune3 3 0 2 <| Cert.empty 3]]))

theorem verified422RLRL : pass twelve[4] survivor4Rows
    (put (dropRow (put (dropRow (allowed twelve[4] sideC[2] sideC[2]) 0 5380) 0 [5636]) 1 4880) 1 [6416]) ac422RLRL = true := by decide +kernel

#print axioms verified422RLRL
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
