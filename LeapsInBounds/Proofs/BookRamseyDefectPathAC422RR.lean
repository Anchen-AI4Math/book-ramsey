module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables04

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac422RR : Front :=
  Front.close (Cert.unary 1 <| Cert.unary 2 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 7 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 0 12 <| Cert.prune 6 12 <| Cert.prune 1 12 <| Cert.prune 7 12 <| Cert.prune 4 10 <| Cert.prune 10 4 <| Cert.prune 5 10 <| Cert.prune 10 5 <| Cert.prune 11 4 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 11 5 <| Cert.branch 0 [
Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 2 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 7 0 <| Cert.prune 6 0 <| Cert.prune 3 0 <| Cert.prune 1 0 <| Cert.branch 6 [
Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 4 6 <| Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 7 2 <| Cert.prune3 1 6 12 <| Cert.empty 1,
Cert.prune 3 6 <| Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 2 6 <| Cert.prune 1 6 <| Cert.prune 8 6 <| Cert.prune3 8 0 6 <| Cert.prune 2 8 <| Cert.prune 9 8 <| Cert.prune3 9 0 6 <| Cert.branch 2 [
Cert.prune 7 2 <| Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 3 2 <| Cert.prune 9 2 <| Cert.prune 8 9 <| Cert.prune3 1 2 12 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 5 11 <| Cert.prune 3 11 <| Cert.prune 4 11 <| Cert.prune 10 1 <| Cert.prune 10 3 <| Cert.prune 7 10 <| Cert.prune 5 7 <| Cert.prune 4 7 <| Cert.branch 7 [
Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune 9 3 <| Cert.prune 8 9 <| Cert.prune 1 8 <| Cert.empty 1,
Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune3 3 2 7 <| Cert.empty 3],
Cert.prune 4 11 <| Cert.prune 1 4 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 8 9 <| Cert.empty 8,
Cert.prune 5 11 <| Cert.prune 1 11 <| Cert.prune 3 11 <| Cert.prune 10 3 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 8 9 <| Cert.empty 8],
Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune 11 2 <| Cert.prune 7 2 <| Cert.prune 10 2 <| Cert.prune 1 9 <| Cert.prune 8 9 <| Cert.prune 7 3 <| Cert.prune 4 9 <| Cert.prune 8 3 <| Cert.prune 5 8 <| Cert.prune 11 5 <| Cert.prune 3 11 <| Cert.prune 10 3 <| Cert.prune3 5 2 3 <| Cert.prune 7 5 <| Cert.prune 1 7 <| Cert.prune 10 5 <| Cert.prune 4 7 <| Cert.prune 8 1 <| Cert.prune 4 8 <| Cert.prune3 7 3 5 <| Cert.empty 7,
Cert.prune 7 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 3 2 <| Cert.prune 9 2 <| Cert.prune 8 9 <| Cert.prune3 1 2 12 <| Cert.branch 10 [
Cert.prune 1 10 <| Cert.prune 5 10 <| Cert.prune 3 10 <| Cert.prune 4 10 <| Cert.prune 11 1 <| Cert.prune 11 3 <| Cert.prune3 7 10 12 <| Cert.prune 1 7 <| Cert.branch 1 [
Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 3 8 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 4 7 <| Cert.prune 8 5 <| Cert.prune 9 8 <| Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 11 4 <| Cert.prune3 5 2 3 <| Cert.empty 5,
Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 4 7 <| Cert.prune 8 5 <| Cert.prune 9 8 <| Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 11 4 <| Cert.prune3 9 1 4 <| Cert.empty 9],
Cert.prune 4 10 <| Cert.prune 1 4 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 8 9 <| Cert.empty 8,
Cert.prune 5 10 <| Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.prune 9 3 <| Cert.prune 4 9 <| Cert.prune 8 9 <| Cert.prune 3 8 <| Cert.empty 3],
Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune 10 2 <| Cert.prune 7 2 <| Cert.prune 11 2 <| Cert.prune 1 9 <| Cert.prune 8 9 <| Cert.prune 7 3 <| Cert.prune 11 9 <| Cert.prune 4 9 <| Cert.prune 8 3 <| Cert.prune 5 8 <| Cert.prune3 11 2 9 <| Cert.empty 11],
Cert.prune 4 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 1 6 <| Cert.prune 7 2 <| Cert.prune 8 6 <| Cert.branch 2 [
Cert.prune 8 2 <| Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 3 2 <| Cert.prune 9 2 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.branch 8 [
Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 9 4 <| Cert.prune 11 4 <| Cert.prune 1 11 <| Cert.prune 7 4 <| Cert.prune 10 4 <| Cert.prune 10 1 <| Cert.prune3 9 6 8 <| Cert.prune 1 9 <| Cert.prune 7 1 <| Cert.branch 7 [
Cert.prune 5 7 <| Cert.prune 3 7 <| Cert.prune 9 5 <| Cert.prune 3 9 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune3 11 1 9 <| Cert.empty 11,
Cert.prune 3 7 <| Cert.prune 10 7 <| Cert.prune 3 10 <| Cert.prune 9 3 <| Cert.prune 5 9 <| Cert.prune 11 3 <| Cert.prune3 11 1 5 <| Cert.empty 11],
Cert.prune 5 8 <| Cert.prune 9 8 <| Cert.prune 4 8 <| Cert.prune 5 9 <| Cert.prune3 9 6 8 <| Cert.prune 1 9 <| Cert.prune3 3 2 8 <| Cert.prune 10 3 <| Cert.branch 9 [
Cert.prune 3 9 <| Cert.prune 11 9 <| Cert.prune 4 9 <| Cert.prune3 11 8 9 <| Cert.prune 4 11 <| Cert.prune 3 11 <| Cert.prune 1 4 <| Cert.prune 5 11 <| Cert.prune 10 4 <| Cert.prune 7 3 <| Cert.prune 7 4 <| Cert.prune3 11 3 4 <| Cert.empty 11,
Cert.prune 4 9 <| Cert.prune 3 9 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune 5 7 <| Cert.prune 10 4 <| Cert.prune 11 3 <| Cert.prune 11 4 <| Cert.prune 1 11 <| Cert.prune 5 11 <| Cert.prune 10 1 <| Cert.prune3 9 1 4 <| Cert.empty 9]],
Cert.prune 9 2 <| Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune 1 9 <| Cert.prune 3 9 <| Cert.branch 9 [
Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 11 4 <| Cert.prune 1 11 <| Cert.prune 7 4 <| Cert.prune 8 4 <| Cert.prune 10 4 <| Cert.prune 10 1 <| Cert.prune3 8 6 9 <| Cert.prune 1 8 <| Cert.prune 7 1 <| Cert.branch 7 [
Cert.prune 3 7 <| Cert.prune 5 7 <| Cert.prune 10 7 <| Cert.prune 5 10 <| Cert.prune 8 5 <| Cert.prune 3 8 <| Cert.prune 11 3 <| Cert.prune3 5 2 3 <| Cert.empty 5,
Cert.prune 3 7 <| Cert.prune 5 7 <| Cert.prune 10 7 <| Cert.prune 3 10 <| Cert.prune 8 3 <| Cert.prune 5 8 <| Cert.prune 11 3 <| Cert.prune3 5 2 3 <| Cert.empty 5],
Cert.prune 5 9 <| Cert.prune 8 9 <| Cert.prune 1 8 <| Cert.prune 4 9 <| Cert.prune 5 8 <| Cert.prune 11 5 <| Cert.prune 3 11 <| Cert.prune 10 3 <| Cert.branch 3 [
Cert.prune 7 3 <| Cert.prune 5 7 <| Cert.prune 10 5 <| Cert.prune 8 3 <| Cert.prune 4 8 <| Cert.prune 11 4 <| Cert.prune 1 11 <| Cert.prune3 6 1 4 <| Cert.empty 6,
Cert.prune 8 3 <| Cert.prune 4 8 <| Cert.prune 7 3 <| Cert.prune3 5 2 3 <| Cert.prune 7 5 <| Cert.prune 10 7 <| Cert.prune 1 10 <| Cert.prune 11 1 <| Cert.prune 4 11 <| Cert.prune3 10 2 7 <| Cert.empty 10]],
Cert.prune 8 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 3 2 <| Cert.prune 9 2 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.branch 8 [
Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 9 4 <| Cert.prune 10 4 <| Cert.prune 1 10 <| Cert.prune 7 4 <| Cert.prune 11 4 <| Cert.prune 11 1 <| Cert.prune3 9 2 8 <| Cert.prune 1 9 <| Cert.prune 7 1 <| Cert.branch 7 [
Cert.prune 5 7 <| Cert.prune 3 7 <| Cert.prune 9 5 <| Cert.prune 3 9 <| Cert.prune 10 3 <| Cert.prune 5 10 <| Cert.empty 5,
Cert.prune 3 7 <| Cert.prune 10 7 <| Cert.prune 3 10 <| Cert.prune 9 3 <| Cert.prune 5 9 <| Cert.prune 11 3 <| Cert.prune3 5 2 3 <| Cert.empty 5],
Cert.prune 5 8 <| Cert.prune 9 8 <| Cert.prune 4 8 <| Cert.prune 5 9 <| Cert.prune3 9 2 8 <| Cert.prune 1 9 <| Cert.prune3 3 2 8 <| Cert.prune 11 3 <| Cert.branch 9 [
Cert.prune 3 9 <| Cert.prune 4 9 <| Cert.prune3 5 2 9 <| Cert.prune 11 5 <| Cert.fail [0, 2, 8, 9],
Cert.prune 4 9 <| Cert.prune 3 9 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune 5 7 <| Cert.prune 10 3 <| Cert.prune 10 4 <| Cert.prune 1 10 <| Cert.prune 5 10 <| Cert.prune 11 5 <| Cert.prune3 9 1 4 <| Cert.empty 9]],
Cert.prune 9 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune 1 9 <| Cert.prune 3 9 <| Cert.prune3 9 0 2 <| Cert.empty 9],
Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 2 6 <| Cert.prune 4 6 <| Cert.prune 7 2 <| Cert.prune 8 6 <| Cert.prune 7 1 <| Cert.prune3 1 6 12 <| Cert.empty 1,
Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 4 6 <| Cert.prune 2 6 <| Cert.prune 1 6 <| Cert.prune 8 6 <| Cert.prune3 8 0 6 <| Cert.prune 2 8 <| Cert.prune 9 8 <| Cert.prune3 9 0 6 <| Cert.branch 2 [
Cert.prune 7 2 <| Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 3 2 <| Cert.prune 9 2 <| Cert.prune 8 9 <| Cert.prune3 1 2 12 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 4 11 <| Cert.prune 3 11 <| Cert.prune 5 11 <| Cert.prune 10 1 <| Cert.prune 10 3 <| Cert.prune 7 10 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.branch 7 [
Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune 9 3 <| Cert.prune 8 9 <| Cert.prune 1 8 <| Cert.empty 1,
Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune3 3 2 7 <| Cert.empty 3],
Cert.prune 4 11 <| Cert.prune 1 11 <| Cert.prune 9 4 <| Cert.prune 5 9 <| Cert.prune 8 5 <| Cert.prune 3 11 <| Cert.prune 7 5 <| Cert.prune 10 5 <| Cert.prune 4 8 <| Cert.prune 7 4 <| Cert.prune 10 4 <| Cert.prune 1 4 <| Cert.prune 3 9 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune 8 1 <| Cert.prune 3 8 <| Cert.prune 9 1 <| Cert.prune 10 1 <| Cert.prune3 11 1 4 <| Cert.empty 11,
Cert.prune 5 11 <| Cert.prune 1 11 <| Cert.prune 3 11 <| Cert.prune 10 3 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 8 9 <| Cert.empty 8],
Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune 4 9 <| Cert.prune 11 2 <| Cert.prune 7 2 <| Cert.prune 10 2 <| Cert.prune 1 9 <| Cert.prune 8 9 <| Cert.prune 7 3 <| Cert.prune 5 9 <| Cert.prune 8 3 <| Cert.prune 4 8 <| Cert.prune 11 4 <| Cert.prune 1 11 <| Cert.prune 10 1 <| Cert.prune3 8 2 9 <| Cert.prune 1 8 <| Cert.prune 7 1 <| Cert.prune 5 8 <| Cert.fail [0, 2, 8, 9],
Cert.prune 7 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 3 2 <| Cert.prune 9 2 <| Cert.prune 8 9 <| Cert.prune3 1 2 12 <| Cert.branch 10 [
Cert.prune 1 10 <| Cert.prune 4 10 <| Cert.prune 3 10 <| Cert.prune 5 10 <| Cert.prune 11 1 <| Cert.prune 11 3 <| Cert.prune3 7 10 12 <| Cert.prune 1 7 <| Cert.branch 1 [
Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 3 8 <| Cert.prune 7 3 <| Cert.prune 4 7 <| Cert.prune 4 1 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 8 9 <| Cert.empty 8,
Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 7 3 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune 8 4 <| Cert.prune 9 8 <| Cert.prune 5 9 <| Cert.prune 4 9 <| Cert.prune 11 4 <| Cert.prune3 11 1 4 <| Cert.empty 11],
Cert.prune 4 10 <| Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.prune 7 10 <| Cert.prune 5 10 <| Cert.prune 11 4 <| Cert.prune 11 3 <| Cert.branch 4 [
Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 5 9 <| Cert.prune 11 5 <| Cert.prune 1 11 <| Cert.prune 1 4 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 7 3 <| Cert.prune3 11 1 9 <| Cert.empty 11,
Cert.prune 8 4 <| Cert.prune 5 8 <| Cert.prune 9 4 <| Cert.prune 11 5 <| Cert.prune 1 11 <| Cert.prune 1 4 <| Cert.prune 8 1 <| Cert.prune 3 8 <| Cert.prune 7 3 <| Cert.prune 9 1 <| Cert.prune3 7 2 3 <| Cert.empty 7],
Cert.prune 5 10 <| Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.prune 9 3 <| Cert.prune 4 9 <| Cert.prune 8 9 <| Cert.prune 3 8 <| Cert.empty 3],
Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune 4 9 <| Cert.prune 10 2 <| Cert.prune 7 2 <| Cert.prune 11 2 <| Cert.prune 1 9 <| Cert.prune 8 9 <| Cert.prune 7 3 <| Cert.prune 11 9 <| Cert.prune 5 9 <| Cert.prune 8 3 <| Cert.prune 4 8 <| Cert.prune3 11 2 9 <| Cert.empty 11],
Cert.prune 5 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 4 6 <| Cert.prune 1 6 <| Cert.prune 7 2 <| Cert.prune 8 6 <| Cert.branch 2 [
Cert.prune 8 2 <| Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 3 2 <| Cert.prune 9 2 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.branch 8 [
Cert.prune 4 8 <| Cert.prune 9 8 <| Cert.prune 5 8 <| Cert.prune 4 9 <| Cert.prune3 9 6 8 <| Cert.prune 1 9 <| Cert.branch 9 [
Cert.prune 11 9 <| Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune3 11 8 9 <| Cert.prune 1 11 <| Cert.prune 5 11 <| Cert.prune 3 5 <| Cert.prune 4 1 <| Cert.prune 7 1 <| Cert.prune 7 5 <| Cert.prune 10 1 <| Cert.prune 10 5 <| Cert.prune3 11 1 5 <| Cert.empty 11,
Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune 4 7 <| Cert.prune 11 3 <| Cert.prune 10 3 <| Cert.prune 10 5 <| Cert.prune3 10 2 7 <| Cert.empty 10],
Cert.prune 5 8 <| Cert.prune 4 8 <| Cert.prune 9 5 <| Cert.prune 11 5 <| Cert.prune 3 11 <| Cert.prune 7 5 <| Cert.prune 10 5 <| Cert.prune 10 3 <| Cert.prune3 3 5 6 <| Cert.empty 3],
Cert.prune 9 2 <| Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune 1 9 <| Cert.prune 3 9 <| Cert.branch 9 [
Cert.prune 4 9 <| Cert.prune 8 9 <| Cert.prune 1 8 <| Cert.prune 5 9 <| Cert.prune 4 8 <| Cert.prune 11 4 <| Cert.prune 1 11 <| Cert.prune 7 1 <| Cert.prune 10 1 <| Cert.branch 4 [
Cert.prune 7 4 <| Cert.prune 10 7 <| Cert.prune 3 10 <| Cert.prune 5 3 <| Cert.prune 5 7 <| Cert.prune 8 3 <| Cert.prune 11 3 <| Cert.prune3 5 2 3 <| Cert.empty 5,
Cert.prune 10 4 <| Cert.prune 7 10 <| Cert.prune 3 7 <| Cert.prune 5 7 <| Cert.prune 5 10 <| Cert.prune3 10 2 4 <| Cert.empty 10],
Cert.prune 5 9 <| Cert.prune 4 9 <| Cert.prune 11 5 <| Cert.prune 3 11 <| Cert.prune 7 5 <| Cert.prune 8 5 <| Cert.prune 10 5 <| Cert.prune 10 3 <| Cert.prune3 3 2 5 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune3 6 3 5 <| Cert.empty 6],
Cert.prune 8 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 3 2 <| Cert.prune 9 2 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.branch 8 [
Cert.prune 4 8 <| Cert.prune 9 8 <| Cert.prune 5 8 <| Cert.prune 4 9 <| Cert.prune3 9 2 8 <| Cert.prune 1 9 <| Cert.branch 9 [
Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune3 11 8 9 <| Cert.prune 4 11 <| Cert.fail [0, 2, 8, 9],
Cert.prune 3 9 <| Cert.prune 5 9 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune 4 7 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 11 5 <| Cert.prune3 10 3 7 <| Cert.empty 10],
Cert.prune 5 8 <| Cert.prune 4 8 <| Cert.prune 9 5 <| Cert.prune 10 5 <| Cert.prune 3 10 <| Cert.prune 7 5 <| Cert.prune 11 5 <| Cert.prune 11 3 <| Cert.prune3 3 5 6 <| Cert.empty 3],
Cert.prune 9 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 3 2 <| Cert.prune 8 2 <| Cert.prune 1 9 <| Cert.prune 3 9 <| Cert.prune3 9 0 2 <| Cert.empty 9],
Cert.prune 3 6 <| Cert.prune 4 6 <| Cert.prune 5 6 <| Cert.prune 2 6 <| Cert.prune 1 6 <| Cert.prune 7 2 <| Cert.prune3 8 6 12 <| Cert.branch 2 [
Cert.prune 3 2 <| Cert.prune 11 2 <| Cert.prune 8 2 <| Cert.prune 10 2 <| Cert.prune 9 3 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune 9 1 <| Cert.prune 11 3 <| Cert.prune 11 9 <| Cert.prune 4 11 <| Cert.prune 1 4 <| Cert.prune 10 1 <| Cert.prune 8 4 <| Cert.prune 5 8 <| Cert.prune3 11 1 4 <| Cert.empty 11,
Cert.prune 9 2 <| Cert.prune 3 2 <| Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 8 2 <| Cert.prune 1 9 <| Cert.prune 3 9 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune 8 1 <| Cert.prune 11 3 <| Cert.prune 10 3 <| Cert.prune 4 7 <| Cert.prune 4 8 <| Cert.prune 5 7 <| Cert.prune 5 8 <| Cert.prune 5 11 <| Cert.prune3 10 2 7 <| Cert.empty 10,
Cert.prune 3 2 <| Cert.prune 10 2 <| Cert.prune 8 2 <| Cert.prune 11 2 <| Cert.prune 9 3 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune 9 1 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 4 7 <| Cert.prune 4 9 <| Cert.prune 5 7 <| Cert.prune 5 9 <| Cert.prune 5 10 <| Cert.prune3 10 3 7 <| Cert.empty 10,
Cert.prune 9 2 <| Cert.prune 3 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 8 2 <| Cert.prune 1 9 <| Cert.prune 3 9 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune 8 1 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 4 7 <| Cert.prune 4 8 <| Cert.prune 5 7 <| Cert.prune 5 8 <| Cert.prune 5 10 <| Cert.prune3 9 0 2 <| Cert.empty 9]],
Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 6 0 <| Cert.prune 10 0 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 11 0 <| Cert.prune 7 0 <| Cert.prune 1 6 <| Cert.prune 2 3 <| Cert.prune 3 2 <| Cert.prune 8 9 <| Cert.prune 9 8 <| Cert.prune3 6 0 12 <| Cert.empty 6,
Cert.prune 7 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 2 7 <| Cert.prune 6 0 <| Cert.prune 1 7 <| Cert.prune 8 9 <| Cert.prune 9 8 <| Cert.prune 3 2 <| Cert.prune3 7 0 12 <| Cert.empty 7,
Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 6 0 <| Cert.prune 11 0 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 10 0 <| Cert.prune 7 0 <| Cert.prune 1 6 <| Cert.prune 2 3 <| Cert.prune 3 2 <| Cert.prune 8 9 <| Cert.prune 9 8 <| Cert.prune3 6 0 12 <| Cert.empty 6,
Cert.prune 7 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 11 0 <| Cert.prune 10 0 <| Cert.prune 2 0 <| Cert.prune 6 0 <| Cert.prune 1 7 <| Cert.prune 8 9 <| Cert.prune 9 8 <| Cert.prune3 7 0 12 <| Cert.empty 7,
Cert.prune 9 0 <| Cert.prune 11 0 <| Cert.prune 8 0 <| Cert.prune 10 0 <| Cert.prune 7 0 <| Cert.prune 2 0 <| Cert.prune 6 0 <| Cert.prune 2 8 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 3 11 <| Cert.prune 2 11 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 10 1 <| Cert.prune 7 1 <| Cert.branch 1 [
Cert.prune 6 1 <| Cert.prune 9 1 <| Cert.prune 8 1 <| Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 2 3 <| Cert.empty 2,
Cert.prune 9 1 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 6 1 <| Cert.prune 4 7 <| Cert.prune 8 9 <| Cert.prune 3 2 <| Cert.prune3 7 1 12 <| Cert.empty 7,
Cert.prune 9 1 <| Cert.prune 8 1 <| Cert.prune 7 1 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 6 1 <| Cert.prune 4 1 <| Cert.prune 3 2 <| Cert.prune3 4 0 1 <| Cert.prune 8 4 <| Cert.prune3 6 0 1 <| Cert.prune3 9 0 1 <| Cert.prune 5 9 <| Cert.prune 3 9 <| Cert.prune 4 9 <| Cert.prune 6 4 <| Cert.prune 2 3 <| Cert.prune 8 2 <| Cert.prune 5 6 <| Cert.prune 5 8 <| Cert.prune3 2 0 1 <| Cert.prune 10 2 <| Cert.prune 7 10 <| Cert.prune 3 2 <| Cert.prune 4 10 <| Cert.prune 5 3 <| Cert.prune 7 3 <| Cert.prune3 5 2 3 <| Cert.empty 5,
Cert.prune 8 1 <| Cert.prune 7 1 <| Cert.prune 9 1 <| Cert.prune 6 1 <| Cert.prune 4 1 <| Cert.prune3 9 1 11 <| Cert.prune 2 9 <| Cert.prune 5 9 <| Cert.prune 3 9 <| Cert.prune 4 9 <| Cert.prune 8 9 <| Cert.prune 6 9 <| Cert.prune 3 2 <| Cert.branch 8 [
Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 5 8 <| Cert.prune 4 8 <| Cert.prune 6 3 <| Cert.prune 6 5 <| Cert.prune 4 6 <| Cert.prune3 2 0 8 <| Cert.prune 10 2 <| Cert.prune 7 10 <| Cert.prune 3 2 <| Cert.prune 4 10 <| Cert.prune 5 3 <| Cert.prune 7 3 <| Cert.fail [0, 2, 8, 9],
Cert.prune 5 8 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 4 8 <| Cert.prune 6 5 <| Cert.branch 5 [
Cert.prune 7 5 <| Cert.prune 10 5 <| Cert.prune 4 7 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 2 6 <| Cert.prune 3 2 <| Cert.prune 3 6 <| Cert.empty 3,
Cert.prune 6 4 <| Cert.prune 10 4 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.branch 2 [
Cert.prune 3 2 <| Cert.prune 7 2 <| Cert.prune 10 2 <| Cert.prune3 7 3 6 <| Cert.empty 7,
Cert.prune 3 2 <| Cert.prune 7 2 <| Cert.prune 10 2 <| Cert.fail [2, 3, 8, 9]],
Cert.prune 2 6 <| Cert.prune 3 2 <| Cert.prune 7 2 <| Cert.prune 10 2 <| Cert.prune 7 10 <| Cert.empty 7]],
Cert.prune 10 5 <| Cert.prune 7 10 <| Cert.prune 3 7 <| Cert.prune 2 3 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 4 7 <| Cert.prune3 5 2 3 <| Cert.empty 5],
Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 6 3 <| Cert.prune 6 4 <| Cert.prune 5 6 <| Cert.prune3 2 0 8 <| Cert.prune 10 2 <| Cert.prune 7 10 <| Cert.prune 3 2 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 7 3 <| Cert.prune3 8 2 3 <| Cert.empty 8,
Cert.prune 3 8 <| Cert.prune 4 8 <| Cert.prune 2 3 <| Cert.prune 5 8 <| Cert.prune 6 2 <| Cert.prune 6 4 <| Cert.prune 5 6 <| Cert.prune3 3 8 9 <| Cert.prune 10 3 <| Cert.prune 7 3 <| Cert.prune 2 3 <| Cert.prune 5 3 <| Cert.prune 10 5 <| Cert.prune 4 10 <| Cert.prune 7 4 <| Cert.prune3 5 2 3 <| Cert.empty 5]],
Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune 1 11 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 10 2 <| Cert.prune 8 2 <| Cert.prune 3 2 <| Cert.prune3 2 0 11 <| Cert.prune 9 2 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 1 9 <| Cert.prune 3 9 <| Cert.prune 8 9 <| Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.branch 9 [
Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 8 9 <| Cert.prune 5 8 <| Cert.prune 4 8 <| Cert.branch 8 [
Cert.prune 1 8 <| Cert.prune 10 1 <| Cert.prune 4 10 <| Cert.prune 3 8 <| Cert.prune 5 10 <| Cert.prune 6 4 <| Cert.prune 7 1 <| Cert.prune 7 4 <| Cert.prune3 9 1 4 <| Cert.empty 9,
Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 6 3 <| Cert.prune3 3 8 9 <| Cert.prune 7 3 <| Cert.prune 10 3 <| Cert.prune 5 10 <| Cert.prune 1 7 <| Cert.prune 6 5 <| Cert.prune 4 6 <| Cert.prune3 9 1 4 <| Cert.empty 9],
Cert.prune 5 9 <| Cert.prune 4 9 <| Cert.prune 8 9 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.branch 8 [
Cert.prune 1 8 <| Cert.prune 10 1 <| Cert.prune 4 10 <| Cert.prune 3 8 <| Cert.prune 5 10 <| Cert.prune 6 4 <| Cert.prune 7 1 <| Cert.prune 7 4 <| Cert.prune3 8 1 4 <| Cert.empty 8,
Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 6 3 <| Cert.prune3 3 8 9 <| Cert.prune 7 3 <| Cert.prune 10 3 <| Cert.prune 5 10 <| Cert.prune 1 7 <| Cert.prune 6 5 <| Cert.prune 4 6 <| Cert.prune3 10 1 5 <| Cert.empty 10]],
Cert.prune 3 11 <| Cert.prune 1 11 <| Cert.prune 2 11 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 10 3 <| Cert.prune 9 3 <| Cert.branch 10 [
Cert.prune 1 10 <| Cert.prune 2 10 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 7 10 <| Cert.prune 7 1 <| Cert.prune3 7 10 12 <| Cert.prune 1 7 <| Cert.branch 1 [
Cert.prune 6 1 <| Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 8 1 <| Cert.prune 8 9 <| Cert.prune 2 9 <| Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 3 6 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 7 2 <| Cert.prune3 6 1 12 <| Cert.empty 6,
Cert.prune 9 1 <| Cert.prune 8 1 <| Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 6 1 <| Cert.prune 8 3 <| Cert.prune3 3 9 11 <| Cert.empty 3,
Cert.prune 8 1 <| Cert.prune 6 1 <| Cert.prune 9 1 <| Cert.prune3 7 1 10 <| Cert.branch 7 [
Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune 6 7 <| Cert.prune3 2 7 10 <| Cert.empty 2,
Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune 8 2 <| Cert.prune3 6 1 7 <| Cert.prune3 4 1 7 <| Cert.prune 9 4 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 5 6 <| Cert.prune 8 4 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 9 5 <| Cert.prune3 8 5 11 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 9 2 <| Cert.prune3 8 0 2 <| Cert.empty 8,
Cert.prune 8 4 <| Cert.prune 5 8 <| Cert.prune 6 5 <| Cert.prune 9 5 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.branch 2 [
Cert.prune 8 2 <| Cert.prune 3 8 <| Cert.prune 9 2 <| Cert.prune3 8 0 2 <| Cert.empty 8,
Cert.prune 8 2 <| Cert.prune 3 8 <| Cert.prune 9 2 <| Cert.prune3 9 0 3 <| Cert.empty 9],
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune3 8 0 2 <| Cert.empty 8]],
Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune3 2 7 10 <| Cert.empty 2,
Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 4 7 <| Cert.prune 5 7 <| Cert.prune 8 2 <| Cert.branch 2 [
Cert.prune 9 2 <| Cert.prune 6 2 <| Cert.prune 8 2 <| Cert.prune 3 9 <| Cert.prune 5 3 <| Cert.prune 6 3 <| Cert.prune 9 5 <| Cert.prune 4 9 <| Cert.prune3 8 0 2 <| Cert.empty 8,
Cert.prune 6 2 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 3 8 <| Cert.prune 5 3 <| Cert.prune 6 3 <| Cert.prune 9 3 <| Cert.prune 8 5 <| Cert.prune 4 8 <| Cert.prune3 5 3 7 <| Cert.empty 5,
Cert.prune 6 2 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 3 8 <| Cert.prune3 8 0 2 <| Cert.empty 8]]],
Cert.prune 4 10 <| Cert.prune 1 10 <| Cert.prune 7 10 <| Cert.prune 2 10 <| Cert.prune 5 10 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 9 4 <| Cert.prune 8 4 <| Cert.prune 1 9 <| Cert.prune 3 9 <| Cert.prune3 7 4 10 <| Cert.prune 3 7 <| Cert.prune3 1 4 12 <| Cert.prune 6 1 <| Cert.prune3 2 4 10 <| Cert.branch 1 [
Cert.prune 8 1 <| Cert.prune 7 1 <| Cert.prune 5 7 <| Cert.prune 2 7 <| Cert.prune 8 2 <| Cert.prune 5 8 <| Cert.prune3 12 1 7 <| Cert.empty 12,
Cert.prune 8 1 <| Cert.prune 7 1 <| Cert.branch 7 [
Cert.prune 2 7 <| Cert.prune 5 7 <| Cert.prune 6 2 <| Cert.prune3 2 7 10 <| Cert.empty 2,
Cert.prune 5 7 <| Cert.prune 2 7 <| Cert.prune3 6 7 10 <| Cert.prune 5 6 <| Cert.branch 5 [
Cert.prune 8 5 <| Cert.prune 2 8 <| Cert.prune 9 5 <| Cert.prune 3 9 <| Cert.prune 6 2 <| Cert.prune3 7 3 5 <| Cert.empty 7,
Cert.prune 3 5 <| Cert.prune 9 3 <| Cert.prune 8 9 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 6 2 <| Cert.prune3 9 0 3 <| Cert.empty 9]]],
Cert.prune 8 4 <| Cert.prune 6 4 <| Cert.prune 9 4 <| Cert.prune 5 8 <| Cert.prune 1 9 <| Cert.prune 3 9 <| Cert.prune3 7 4 10 <| Cert.prune 3 7 <| Cert.prune3 2 4 10 <| Cert.branch 1 [
Cert.prune 6 1 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 9 2 <| Cert.prune3 12 1 6 <| Cert.empty 12,
Cert.prune 7 1 <| Cert.prune 5 7 <| Cert.prune 2 7 <| Cert.prune 8 1 <| Cert.prune 9 5 <| Cert.prune 6 1 <| Cert.prune 6 5 <| Cert.prune3 12 1 7 <| Cert.empty 12,
Cert.prune 8 1 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 7 1 <| Cert.prune 6 1 <| Cert.prune3 8 1 4 <| Cert.empty 8],
Cert.prune 6 4 <| Cert.prune 9 4 <| Cert.prune 8 4 <| Cert.prune 5 9 <| Cert.prune3 7 4 10 <| Cert.prune 3 7 <| Cert.prune3 9 4 10 <| Cert.prune 3 9 <| Cert.prune 8 3 <| Cert.prune 6 3 <| Cert.prune 2 3 <| Cert.prune 5 6 <| Cert.prune3 2 0 3 <| Cert.prune 6 2 <| Cert.prune 1 6 <| Cert.prune 8 6 <| Cert.prune 1 8 <| Cert.prune3 9 3 11 <| Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune 7 1 <| Cert.prune3 9 1 4 <| Cert.empty 9],
Cert.prune 2 10 <| Cert.prune 5 10 <| Cert.prune 1 10 <| Cert.prune 7 10 <| Cert.prune 4 10 <| Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune3 7 10 12 <| Cert.prune 1 7 <| Cert.branch 7 [
Cert.prune 3 7 <| Cert.prune 4 7 <| Cert.prune 6 7 <| Cert.branch 1 [
Cert.prune 9 1 <| Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 3 9 <| Cert.prune 2 3 <| Cert.prune 6 2 <| Cert.empty 6,
Cert.prune 9 1 <| Cert.prune 8 1 <| Cert.prune 3 9 <| Cert.prune 2 3 <| Cert.prune 2 9 <| Cert.empty 2,
Cert.prune 8 1 <| Cert.prune 6 1 <| Cert.prune 9 1 <| Cert.prune3 5 1 10 <| Cert.prune 9 5 <| Cert.branch 5 [
Cert.prune 8 5 <| Cert.prune 6 5 <| Cert.prune 4 8 <| Cert.prune3 3 5 10 <| Cert.prune 2 3 <| Cert.prune 6 2 <| Cert.prune 4 6 <| Cert.prune 9 4 <| Cert.prune3 9 1 4 <| Cert.empty 9,
Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune 4 8 <| Cert.prune 9 4 <| Cert.prune3 9 1 4 <| Cert.empty 9]],
Cert.prune 3 7 <| Cert.prune 4 7 <| Cert.prune3 1 7 10 <| Cert.empty 1],
Cert.prune 5 10 <| Cert.prune 1 10 <| Cert.prune 7 10 <| Cert.prune 2 10 <| Cert.prune 4 10 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune3 2 5 10 <| Cert.prune 8 2 <| Cert.prune 7 2 <| Cert.prune 3 8 <| Cert.prune 6 2 <| Cert.prune 9 2 <| Cert.prune 9 8 <| Cert.prune 3 9 <| Cert.prune3 3 0 2 <| Cert.empty 3,
Cert.prune 8 5 <| Cert.prune 6 5 <| Cert.prune 9 5 <| Cert.prune 4 8 <| Cert.prune 1 6 <| Cert.prune3 2 5 10 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 3 2 <| Cert.prune 1 6 <| Cert.prune 3 9 <| Cert.prune3 3 2 5 <| Cert.empty 3,
Cert.prune 9 5 <| Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune 4 9 <| Cert.prune 1 9 <| Cert.prune 3 9 <| Cert.prune3 2 5 10 <| Cert.prune 8 2 <| Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 3 8 <| Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune 1 6 <| Cert.prune3 3 2 5 <| Cert.empty 3]],
Cert.prune 4 11 <| Cert.prune 3 11 <| Cert.prune 1 11 <| Cert.prune 2 11 <| Cert.prune 5 11 <| Cert.prune 9 4 <| Cert.prune 10 4 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 8 4 <| Cert.prune 1 4 <| Cert.prune 1 6 <| Cert.prune3 1 4 11 <| Cert.prune 6 1 <| Cert.prune3 1 4 12 <| Cert.branch 6 [
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 8 2 <| Cert.branch 1 [
Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 2 3 <| Cert.prune 2 9 <| Cert.empty 2,
Cert.prune 8 1 <| Cert.prune 10 1 <| Cert.prune 7 1 <| Cert.prune 2 10 <| Cert.prune 5 8 <| Cert.prune 9 1 <| Cert.prune3 7 1 12 <| Cert.empty 7,
Cert.prune 10 1 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 2 10 <| Cert.prune 9 1 <| Cert.branch 10 [
Cert.prune 5 10 <| Cert.prune 7 10 <| Cert.prune 3 10 <| Cert.prune 5 7 <| Cert.branch 5 [
Cert.prune 8 5 <| Cert.prune 3 8 <| Cert.prune 2 3 <| Cert.prune 2 8 <| Cert.empty 2,
Cert.prune 3 5 <| Cert.prune 8 3 <| Cert.prune 9 8 <| Cert.prune 2 9 <| Cert.prune 3 2 <| Cert.prune 7 2 <| Cert.prune3 5 2 3 <| Cert.empty 5],
Cert.prune 3 10 <| Cert.prune 5 3 <| Cert.prune 7 10 <| Cert.prune 2 7 <| Cert.prune 8 3 <| Cert.prune 9 2 <| Cert.prune 8 9 <| Cert.empty 8],
Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 2 3 <| Cert.prune 2 9 <| Cert.empty 2],
Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 3 6 <| Cert.branch 1 [
Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 10 1 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 5 9 <| Cert.prune 2 9 <| Cert.prune 2 3 <| Cert.prune 8 2 <| Cert.prune 5 8 <| Cert.prune 2 10 <| Cert.prune 3 2 <| Cert.prune 7 3 <| Cert.prune 5 3 <| Cert.prune 10 3 <| Cert.prune3 9 0 2 <| Cert.empty 9,
Cert.prune 10 1 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 2 10 <| Cert.prune 3 8 <| Cert.prune3 7 1 12 <| Cert.empty 7,
Cert.prune 10 1 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 2 10 <| Cert.branch 10 [
Cert.prune 3 10 <| Cert.prune 5 10 <| Cert.prune 7 10 <| Cert.prune 5 7 <| Cert.branch 5 [
Cert.prune 8 5 <| Cert.prune 2 8 <| Cert.prune 3 2 <| Cert.prune 3 8 <| Cert.empty 3,
Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune3 7 5 10 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune3 2 7 10 <| Cert.empty 2],
Cert.prune 5 10 <| Cert.prune 3 10 <| Cert.prune 7 10 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune3 2 7 10 <| Cert.empty 2],
Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 5 9 <| Cert.prune 10 1 <| Cert.prune 2 9 <| Cert.prune 2 3 <| Cert.prune 8 2 <| Cert.prune 5 8 <| Cert.prune3 2 0 1 <| Cert.prune 3 2 <| Cert.prune 7 3 <| Cert.prune 10 3 <| Cert.prune 5 3 <| Cert.prune3 5 2 3 <| Cert.empty 5],
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 2 3 <| Cert.empty 2],
Cert.prune 7 4 <| Cert.prune 6 4 <| Cert.prune 8 4 <| Cert.prune 5 7 <| Cert.prune 1 4 <| Cert.prune3 1 4 12 <| Cert.prune 7 1 <| Cert.prune3 1 4 11 <| Cert.prune3 10 4 11 <| Cert.branch 7 [
Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 10 7 <| Cert.prune 5 10 <| Cert.prune 3 5 <| Cert.prune 10 3 <| Cert.prune3 1 4 7 <| Cert.prune 10 1 <| Cert.prune 2 10 <| Cert.prune3 2 7 10 <| Cert.empty 2,
Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 10 2 <| Cert.prune 8 2 <| Cert.prune3 1 4 7 <| Cert.prune 10 1 <| Cert.branch 10 [
Cert.prune 3 10 <| Cert.prune 5 10 <| Cert.prune3 3 7 10 <| Cert.empty 3,
Cert.prune 3 10 <| Cert.prune 5 10 <| Cert.prune3 5 7 10 <| Cert.empty 5]],
Cert.prune 8 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 5 8 <| Cert.prune 1 4 <| Cert.prune3 8 4 11 <| Cert.empty 8],
Cert.prune 5 11 <| Cert.prune 3 11 <| Cert.prune 1 11 <| Cert.prune 2 11 <| Cert.prune 4 11 <| Cert.prune 9 5 <| Cert.prune 10 5 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 8 5 <| Cert.prune3 3 5 11 <| Cert.branch 6 [
Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 2 3 <| Cert.empty 2,
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 4 6 <| Cert.prune 1 6 <| Cert.prune 8 2 <| Cert.branch 3 [
Cert.prune 8 3 <| Cert.prune 10 3 <| Cert.prune 7 3 <| Cert.prune 2 3 <| Cert.prune 9 3 <| Cert.prune 2 8 <| Cert.prune 9 8 <| Cert.prune 2 9 <| Cert.prune 7 2 <| Cert.branch 7 [
Cert.prune 1 7 <| Cert.prune 4 7 <| Cert.prune3 1 7 12 <| Cert.empty 1,
Cert.prune 4 7 <| Cert.prune 1 7 <| Cert.prune 10 7 <| Cert.prune 1 10 <| Cert.branch 1 [
Cert.prune 8 1 <| Cert.prune 4 8 <| Cert.prune 9 1 <| Cert.fail [2, 3, 8, 9],
Cert.prune 8 1 <| Cert.prune 4 8 <| Cert.prune 9 1 <| Cert.fail [2, 3, 8, 9]]],
Cert.prune 9 3 <| Cert.prune 2 3 <| Cert.prune 8 3 <| Cert.prune 1 9 <| Cert.prune 7 3 <| Cert.prune 4 9 <| Cert.prune 10 3 <| Cert.prune3 2 3 5 <| Cert.prune 7 2 <| Cert.prune 1 7 <| Cert.prune 4 7 <| Cert.prune 10 2 <| Cert.prune3 10 3 7 <| Cert.empty 10,
Cert.prune 2 3 <| Cert.prune 7 3 <| Cert.prune 9 2 <| Cert.prune 8 9 <| Cert.prune 1 9 <| Cert.prune 4 9 <| Cert.prune 10 3 <| Cert.prune3 2 3 5 <| Cert.prune 7 2 <| Cert.prune 1 7 <| Cert.prune 4 7 <| Cert.prune 10 2 <| Cert.prune3 10 3 7 <| Cert.empty 10,
Cert.prune 8 3 <| Cert.prune 7 3 <| Cert.prune 2 3 <| Cert.prune 10 3 <| Cert.prune 9 3 <| Cert.prune 2 8 <| Cert.prune 7 2 <| Cert.prune 9 8 <| Cert.prune 2 9 <| Cert.prune 10 2 <| Cert.prune3 8 2 12 <| Cert.prune 1 8 <| Cert.prune 4 8 <| Cert.prune 9 8 <| Cert.prune 1 9 <| Cert.prune 4 9 <| Cert.fail [2, 3, 8, 9]],
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 4 6 <| Cert.prune 1 6 <| Cert.prune3 3 5 6 <| Cert.prune 10 3 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 2 3 <| Cert.prune 9 3 <| Cert.prune 8 2 <| Cert.branch 2 [
Cert.prune 7 2 <| Cert.prune 1 7 <| Cert.prune 9 2 <| Cert.prune 4 7 <| Cert.prune 1 9 <| Cert.prune 4 9 <| Cert.prune3 10 2 7 <| Cert.empty 10,
Cert.prune 7 2 <| Cert.prune 9 2 <| Cert.prune3 8 0 2 <| Cert.prune 4 8 <| Cert.prune 1 8 <| Cert.prune 9 8 <| Cert.prune 1 9 <| Cert.prune3 9 0 2 <| Cert.empty 9],
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 2 3 <| Cert.empty 2],
Cert.prune 7 5 <| Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune 4 7 <| Cert.prune 1 7 <| Cert.prune 1 6 <| Cert.prune3 7 5 11 <| Cert.prune 3 7 <| Cert.prune 2 3 <| Cert.prune 7 2 <| Cert.prune 1 7 <| Cert.prune 10 7 <| Cert.prune3 10 5 7 <| Cert.prune 4 10 <| Cert.prune 1 10 <| Cert.branch 10 [
Cert.prune 3 10 <| Cert.prune 8 3 <| Cert.prune 6 3 <| Cert.prune 2 3 <| Cert.prune 8 6 <| Cert.prune 1 8 <| Cert.prune 9 1 <| Cert.prune 2 9 <| Cert.prune 4 8 <| Cert.prune3 10 2 7 <| Cert.empty 10,
Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 8 2 <| Cert.branch 1 [
Cert.prune 6 1 <| Cert.prune 9 1 <| Cert.prune 8 1 <| Cert.prune 8 9 <| Cert.empty 8,
Cert.prune 9 1 <| Cert.prune 8 1 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 4 9 <| Cert.prune 6 1 <| Cert.prune3 8 9 11 <| Cert.prune 4 8 <| Cert.prune 6 4 <| Cert.branch 2 [
Cert.prune 3 2 <| Cert.prune 6 2 <| Cert.prune 8 2 <| Cert.prune3 12 2 8 <| Cert.empty 12,
Cert.prune 3 2 <| Cert.prune 6 2 <| Cert.prune 8 2 <| Cert.fail [0, 2, 8, 9]],
Cert.prune 8 1 <| Cert.prune 6 1 <| Cert.prune 9 1 <| Cert.prune 4 8 <| Cert.branch 4 [
Cert.prune 9 4 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 6 4 <| Cert.branch 2 [
Cert.prune 3 2 <| Cert.prune 6 2 <| Cert.prune 8 2 <| Cert.fail [2, 3, 8, 9],
Cert.prune 3 2 <| Cert.prune 6 2 <| Cert.prune 8 2 <| Cert.fail [0, 2, 8, 9]],
Cert.prune 6 4 <| Cert.prune 2 6 <| Cert.prune 8 2 <| Cert.prune 3 2 <| Cert.prune 3 6 <| Cert.prune 9 3 <| Cert.prune3 9 1 4 <| Cert.empty 9]]],
Cert.prune 8 5 <| Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 4 8 <| Cert.prune 3 8 <| Cert.prune 1 6 <| Cert.prune3 8 5 11 <| Cert.empty 8]],
Cert.prune 8 0 <| Cert.prune 11 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 7 0 <| Cert.prune 2 0 <| Cert.prune 6 0 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 3 11 <| Cert.prune 9 11 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 2 11 <| Cert.prune 10 1 <| Cert.prune 7 1 <| Cert.prune 1 9 <| Cert.prune3 9 0 11 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 8 3 <| Cert.branch 9 [
Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 8 9 <| Cert.prune 1 8 <| Cert.prune 7 1 <| Cert.prune 6 1 <| Cert.prune 3 8 <| Cert.prune3 8 9 11 <| Cert.prune 2 8 <| Cert.prune 4 8 <| Cert.prune3 6 1 9 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 5 8 <| Cert.prune 6 3 <| Cert.prune 6 5 <| Cert.prune 2 6 <| Cert.prune 4 6 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 7 10 <| Cert.prune 3 2 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 7 3 <| Cert.prune3 7 3 6 <| Cert.empty 7,
Cert.prune 7 2 <| Cert.prune 3 2 <| Cert.prune 10 3 <| Cert.prune3 5 2 3 <| Cert.prune 7 5 <| Cert.prune 4 7 <| Cert.prune 10 4 <| Cert.fail [2, 3, 5, 8]],
Cert.prune 3 8 <| Cert.prune 5 8 <| Cert.prune 6 8 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 7 10 <| Cert.prune 4 10 <| Cert.prune 6 2 <| Cert.prune 4 6 <| Cert.empty 4,
Cert.prune 7 2 <| Cert.prune 3 2 <| Cert.prune 6 2 <| Cert.prune 10 2 <| Cert.prune 5 6 <| Cert.branch 3 [
Cert.prune 6 3 <| Cert.prune 4 6 <| Cert.prune 10 3 <| Cert.prune3 5 2 3 <| Cert.prune 7 5 <| Cert.prune 4 7 <| Cert.prune 10 4 <| Cert.fail [2, 3, 5, 6],
Cert.prune 10 3 <| Cert.prune 5 10 <| Cert.prune 6 3 <| Cert.prune 4 6 <| Cert.prune 7 4 <| Cert.prune3 5 2 3 <| Cert.empty 5],
Cert.prune 6 2 <| Cert.prune 5 6 <| Cert.prune 7 2 <| Cert.prune 3 2 <| Cert.prune 4 6 <| Cert.prune 7 5 <| Cert.prune 10 2 <| Cert.prune 10 5 <| Cert.prune3 3 5 6 <| Cert.empty 3]],
Cert.prune 5 9 <| Cert.prune 4 9 <| Cert.prune 8 9 <| Cert.prune3 8 9 11 <| Cert.prune 2 8 <| Cert.prune 5 8 <| Cert.prune 3 8 <| Cert.branch 1 [
Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 3 8 <| Cert.prune 4 8 <| Cert.prune 2 6 <| Cert.prune 3 2 <| Cert.empty 3,
Cert.prune 7 1 <| Cert.prune 8 1 <| Cert.prune 3 8 <| Cert.prune 6 8 <| Cert.prune 4 8 <| Cert.prune 6 1 <| Cert.prune 5 6 <| Cert.prune 7 5 <| Cert.prune 10 5 <| Cert.prune 2 3 <| Cert.prune 6 2 <| Cert.prune 4 6 <| Cert.prune 4 7 <| Cert.prune 10 4 <| Cert.prune3 10 1 4 <| Cert.empty 10,
Cert.prune 7 1 <| Cert.prune 6 1 <| Cert.prune 8 1 <| Cert.prune 4 1 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 4 8 <| Cert.prune 6 3 <| Cert.prune 2 3 <| Cert.prune 6 2 <| Cert.prune 6 4 <| Cert.prune 5 6 <| Cert.prune3 3 8 9 <| Cert.prune 10 3 <| Cert.prune 7 3 <| Cert.prune 2 3 <| Cert.prune 5 3 <| Cert.prune 10 5 <| Cert.prune 4 10 <| Cert.prune 7 4 <| Cert.prune3 5 2 3 <| Cert.empty 5,
Cert.prune 4 8 <| Cert.prune 3 8 <| Cert.prune 10 4 <| Cert.prune 6 8 <| Cert.prune 2 10 <| Cert.prune3 4 1 8 <| Cert.empty 4]]],
Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.prune 9 11 <| Cert.prune 1 11 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 10 2 <| Cert.prune 3 2 <| Cert.prune3 9 0 11 <| Cert.empty 9,
Cert.prune 3 11 <| Cert.prune 9 11 <| Cert.prune 1 11 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 2 11 <| Cert.prune 3 9 <| Cert.prune 10 3 <| Cert.prune 2 3 <| Cert.prune3 9 0 11 <| Cert.prune 2 9 <| Cert.prune 1 9 <| Cert.prune 10 2 <| Cert.branch 9 [
Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 8 9 <| Cert.prune3 8 9 11 <| Cert.prune 2 8 <| Cert.prune 4 8 <| Cert.branch 2 [
Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 3 2 <| Cert.prune 7 3 <| Cert.prune 1 6 <| Cert.branch 3 [
Cert.prune 6 3 <| Cert.prune 5 6 <| Cert.prune 8 3 <| Cert.prune 1 8 <| Cert.prune 4 6 <| Cert.prune 7 1 <| Cert.prune 10 1 <| Cert.prune3 4 1 9 <| Cert.empty 4,
Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune 5 3 <| Cert.prune3 5 2 3 <| Cert.empty 5],
Cert.prune 7 2 <| Cert.prune 6 2 <| Cert.prune 3 2 <| Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune 1 8 <| Cert.prune 10 1 <| Cert.prune 7 10 <| Cert.prune 5 7 <| Cert.prune 7 1 <| Cert.prune 3 7 <| Cert.prune 8 3 <| Cert.prune 4 7 <| Cert.prune 5 8 <| Cert.prune3 4 1 9 <| Cert.empty 4],
Cert.prune 5 9 <| Cert.prune 4 9 <| Cert.prune 8 9 <| Cert.prune3 8 9 11 <| Cert.prune 2 8 <| Cert.prune 5 8 <| Cert.branch 2 [
Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 3 2 <| Cert.prune 7 3 <| Cert.prune 1 6 <| Cert.branch 3 [
Cert.prune 6 3 <| Cert.prune 4 6 <| Cert.prune 8 3 <| Cert.prune 1 8 <| Cert.prune 5 6 <| Cert.prune 7 1 <| Cert.prune 10 1 <| Cert.prune3 4 1 8 <| Cert.empty 4,
Cert.prune 6 3 <| Cert.prune 8 3 <| Cert.prune3 8 2 3 <| Cert.prune 4 8 <| Cert.prune 1 8 <| Cert.prune 7 1 <| Cert.prune 10 1 <| Cert.prune 6 4 <| Cert.prune 5 6 <| Cert.prune3 5 2 3 <| Cert.prune 7 5 <| Cert.prune 4 7 <| Cert.prune 10 4 <| Cert.prune3 7 3 5 <| Cert.empty 7],
Cert.prune 7 2 <| Cert.prune 6 2 <| Cert.prune 3 2 <| Cert.prune 6 3 <| Cert.prune 1 6 <| Cert.branch 3 [
Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 1 8 <| Cert.prune 4 7 <| Cert.prune 4 8 <| Cert.prune 5 7 <| Cert.prune 10 1 <| Cert.prune3 4 1 8 <| Cert.empty 4,
Cert.prune 8 3 <| Cert.prune 7 3 <| Cert.prune3 8 2 3 <| Cert.prune 4 8 <| Cert.prune 1 8 <| Cert.prune 7 1 <| Cert.prune 10 7 <| Cert.prune 1 10 <| Cert.empty 1]]],
Cert.prune 4 11 <| Cert.prune 3 11 <| Cert.prune 1 11 <| Cert.prune 9 11 <| Cert.prune 5 11 <| Cert.prune 2 11 <| Cert.prune 10 4 <| Cert.prune3 9 0 11 <| Cert.prune 2 9 <| Cert.prune 1 9 <| Cert.prune 5 9 <| Cert.prune 3 9 <| Cert.prune 8 9 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 8 3 <| Cert.prune3 8 9 11 <| Cert.prune 1 8 <| Cert.prune 7 1 <| Cert.prune 10 1 <| Cert.prune 3 8 <| Cert.prune 5 8 <| Cert.prune 6 1 <| Cert.prune 4 8 <| Cert.prune 6 8 <| Cert.prune 2 10 <| Cert.prune3 6 1 8 <| Cert.branch 2 [
Cert.prune 7 2 <| Cert.prune 6 2 <| Cert.prune 3 2 <| Cert.prune 5 6 <| Cert.branch 3 [
Cert.prune 6 3 <| Cert.prune 4 6 <| Cert.prune 7 4 <| Cert.prune 5 7 <| Cert.prune 10 3 <| Cert.prune3 5 2 3 <| Cert.empty 5,
Cert.prune 6 3 <| Cert.prune 4 6 <| Cert.prune 7 4 <| Cert.prune 5 7 <| Cert.prune 10 3 <| Cert.prune3 5 2 3 <| Cert.empty 5],
Cert.prune 6 2 <| Cert.prune 7 2 <| Cert.prune 3 2 <| Cert.branch 3 [
Cert.prune 7 3 <| Cert.prune 4 7 <| Cert.prune 6 4 <| Cert.prune 10 3 <| Cert.prune 5 10 <| Cert.prune3 5 2 3 <| Cert.empty 5,
Cert.prune 10 3 <| Cert.prune 5 10 <| Cert.prune 7 3 <| Cert.prune3 5 2 3 <| Cert.empty 5]],
Cert.prune 5 11 <| Cert.prune 3 11 <| Cert.prune 1 11 <| Cert.prune 9 11 <| Cert.prune 4 11 <| Cert.prune 2 11 <| Cert.prune 10 5 <| Cert.prune3 9 0 11 <| Cert.prune 2 9 <| Cert.prune 1 9 <| Cert.prune 4 9 <| Cert.prune 3 9 <| Cert.prune 8 9 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 8 3 <| Cert.prune3 5 9 11 <| Cert.prune 8 5 <| Cert.prune 4 8 <| Cert.prune 6 8 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune3 3 5 11 <| Cert.branch 8 [
Cert.prune 1 8 <| Cert.prune 7 1 <| Cert.prune 3 8 <| Cert.prune 10 1 <| Cert.prune 6 1 <| Cert.prune 7 3 <| Cert.prune3 4 1 8 <| Cert.empty 4,
Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 2 3 <| Cert.prune 6 2 <| Cert.prune 1 6 <| Cert.prune 4 6 <| Cert.prune3 2 6 8 <| Cert.prune 10 2 <| Cert.prune 7 2 <| Cert.prune 3 2 <| Cert.prune 7 3 <| Cert.prune3 8 2 3 <| Cert.empty 8],
Cert.prune 7 5 <| Cert.prune 6 5 <| Cert.prune 2 6 <| Cert.prune 10 2 <| Cert.prune 3 2 <| Cert.prune 4 7 <| Cert.prune3 7 5 11 <| Cert.prune 3 7 <| Cert.prune 10 3 <| Cert.prune 2 3 <| Cert.prune 4 10 <| Cert.prune 7 2 <| Cert.prune 8 3 <| Cert.prune 1 8 <| Cert.prune 6 1 <| Cert.prune 6 2 <| Cert.prune3 6 1 4 <| Cert.empty 6]],
Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 7 0 <| Cert.prune 6 0 <| Cert.prune 8 9 <| Cert.prune 9 8 <| Cert.prune3 1 0 12 <| Cert.prune3 2 0 12 <| Cert.branch 10 [
Cert.prune 1 10 <| Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 7 1 <| Cert.prune 6 1 <| Cert.prune 11 1 <| Cert.prune3 4 10 12 <| Cert.branch 1 [
Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune 8 1 <| Cert.prune 4 1 <| Cert.prune 2 3 <| Cert.prune 3 2 <| Cert.prune 9 3 <| Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 8 9 <| Cert.prune 5 8 <| Cert.prune 4 8 <| Cert.prune 3 8 <| Cert.prune 11 4 <| Cert.prune 2 3 <| Cert.prune3 7 0 1 <| Cert.prune 4 7 <| Cert.prune 6 4 <| Cert.prune 3 7 <| Cert.prune 2 3 <| Cert.prune 6 2 <| Cert.prune 5 6 <| Cert.prune 7 2 <| Cert.prune 5 7 <| Cert.prune 3 5 <| Cert.prune 11 3 <| Cert.prune 2 3 <| Cert.prune 8 2 <| Cert.prune3 9 2 3 <| Cert.empty 9,
Cert.prune 8 1 <| Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune 9 1 <| Cert.prune 6 8 <| Cert.prune 2 3 <| Cert.prune 3 2 <| Cert.prune 8 3 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 9 8 <| Cert.prune 5 9 <| Cert.prune 6 8 <| Cert.prune 3 9 <| Cert.prune 4 9 <| Cert.prune 11 5 <| Cert.prune 5 6 <| Cert.prune 7 5 <| Cert.prune 2 3 <| Cert.prune3 7 0 1 <| Cert.prune 2 7 <| Cert.prune 3 2 <| Cert.prune 3 7 <| Cert.empty 3],
Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 1 10 <| Cert.prune 11 2 <| Cert.prune3 2 0 10 <| Cert.empty 2,
Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 4 10 <| Cert.prune 5 10 <| Cert.prune 1 10 <| Cert.prune 11 3 <| Cert.prune3 7 10 12 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 2 11 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 7 1 <| Cert.prune 6 1 <| Cert.branch 1 [
Cert.prune 9 1 <| Cert.prune 3 9 <| Cert.prune 8 1 <| Cert.prune 2 9 <| Cert.prune3 7 0 1 <| Cert.branch 9 [
Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 8 9 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune3 6 1 9 <| Cert.prune 4 6 <| Cert.prune 7 4 <| Cert.prune 2 7 <| Cert.prune 3 2 <| Cert.prune 6 2 <| Cert.prune 5 6 <| Cert.prune 8 2 <| Cert.prune 6 8 <| Cert.empty 6,
Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 8 9 <| Cert.prune 3 9 <| Cert.prune 8 3 <| Cert.prune 2 8 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 6 8 <| Cert.prune 6 2 <| Cert.prune3 6 8 9 <| Cert.empty 6],
Cert.prune 8 1 <| Cert.prune 3 8 <| Cert.prune 9 1 <| Cert.prune 2 8 <| Cert.prune 7 2 <| Cert.prune 3 2 <| Cert.prune 8 3 <| Cert.prune 4 8 <| Cert.prune 5 8 <| Cert.prune 6 8 <| Cert.prune 9 8 <| Cert.prune 4 9 <| Cert.prune 5 9 <| Cert.prune 7 3 <| Cert.prune 5 6 <| Cert.prune 7 5 <| Cert.prune 4 7 <| Cert.prune 6 4 <| Cert.prune3 9 1 11 <| Cert.empty 9],
Cert.prune 2 11 <| Cert.prune 4 11 <| Cert.prune 5 11 <| Cert.prune 1 11 <| Cert.prune3 2 0 11 <| Cert.empty 2,
Cert.prune 4 11 <| Cert.prune 2 11 <| Cert.prune 5 11 <| Cert.prune 1 11 <| Cert.prune 9 4 <| Cert.prune 5 9 <| Cert.prune 8 9 <| Cert.prune 4 8 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 5 8 <| Cert.prune3 8 4 11 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune 7 2 <| Cert.prune 9 8 <| Cert.prune 6 8 <| Cert.prune 3 2 <| Cert.prune 7 3 <| Cert.prune 5 6 <| Cert.prune 7 5 <| Cert.prune 1 7 <| Cert.prune 6 1 <| Cert.prune3 9 4 11 <| Cert.empty 9,
Cert.prune 5 11 <| Cert.prune 2 11 <| Cert.prune 4 11 <| Cert.prune 1 11 <| Cert.prune 9 5 <| Cert.prune 4 9 <| Cert.prune 8 9 <| Cert.prune 5 8 <| Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 4 8 <| Cert.prune 1 6 <| Cert.prune3 3 0 5 <| Cert.prune 8 3 <| Cert.prune 1 8 <| Cert.prune 9 8 <| Cert.prune 2 8 <| Cert.prune 3 9 <| Cert.prune 6 1 <| Cert.prune 6 2 <| Cert.prune 4 6 <| Cert.prune 7 4 <| Cert.prune 2 7 <| Cert.prune3 9 5 11 <| Cert.empty 9],
Cert.prune 4 10 <| Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 7 10 <| Cert.prune 5 10 <| Cert.prune 1 10 <| Cert.prune 11 10 <| Cert.prune3 7 0 10 <| Cert.prune3 7 10 12 <| Cert.branch 4 [
Cert.prune 6 4 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 8 9 <| Cert.empty 8,
Cert.prune 6 4 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 5 9 <| Cert.prune 1 4 <| Cert.prune 5 8 <| Cert.prune 11 5 <| Cert.prune 3 5 <| Cert.prune 3 9 <| Cert.prune 9 3 <| Cert.prune 1 9 <| Cert.prune3 1 0 4 <| Cert.prune 11 1 <| Cert.branch 5 [
Cert.prune 3 5 <| Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 2 3 <| Cert.branch 9 [
Cert.prune 3 9 <| Cert.prune 2 9 <| Cert.prune 8 9 <| Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune3 2 0 9 <| Cert.branch 8 [
Cert.prune 1 8 <| Cert.prune 7 1 <| Cert.prune 3 7 <| Cert.prune 6 1 <| Cert.prune 2 7 <| Cert.prune 2 8 <| Cert.prune3 6 8 9 <| Cert.empty 6,
Cert.prune 2 8 <| Cert.prune 3 2 <| Cert.prune 6 3 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune 11 2 <| Cert.prune3 12 1 7 <| Cert.empty 12],
Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 6 2 <| Cert.prune 1 6 <| Cert.prune 8 9 <| Cert.prune 7 3 <| Cert.prune3 8 6 9 <| Cert.empty 8],
Cert.prune 6 5 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 5 <| Cert.prune 3 7 <| Cert.prune 2 3 <| Cert.empty 2],
Cert.prune 6 4 <| Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 5 8 <| Cert.prune 1 4 <| Cert.prune 5 9 <| Cert.prune 3 8 <| Cert.prune3 11 4 10 <| Cert.prune 5 11 <| Cert.prune 1 11 <| Cert.prune 3 5 <| Cert.prune3 1 4 10 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 3 5 <| Cert.prune 2 3 <| Cert.branch 11 [
Cert.prune 3 11 <| Cert.prune 2 11 <| Cert.prune 7 3 <| Cert.prune 8 3 <| Cert.prune 6 8 <| Cert.prune 1 6 <| Cert.prune 9 3 <| Cert.prune 2 9 <| Cert.prune3 2 0 11 <| Cert.empty 2,
Cert.prune 2 11 <| Cert.prune 3 11 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 3 2 <| Cert.prune 3 6 <| Cert.empty 3,
Cert.prune 8 6 <| Cert.prune 2 8 <| Cert.prune 3 2 <| Cert.prune 1 6 <| Cert.prune 7 2 <| Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune 9 1 <| Cert.prune3 9 1 4 <| Cert.empty 9,
Cert.prune 2 6 <| Cert.prune 3 2 <| Cert.prune 8 6 <| Cert.prune 1 6 <| Cert.prune 7 2 <| Cert.prune 9 2 <| Cert.prune 9 8 <| Cert.prune 1 9 <| Cert.prune 3 9 <| Cert.prune 7 1 <| Cert.prune3 12 1 7 <| Cert.empty 12]],
Cert.prune 6 5 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 5 <| Cert.prune 1 6 <| Cert.prune 3 7 <| Cert.prune 2 3 <| Cert.prune 9 2 <| Cert.prune 8 3 <| Cert.prune 1 7 <| Cert.prune 3 2 <| Cert.prune 11 2 <| Cert.prune3 11 0 2 <| Cert.empty 11]],
Cert.prune 5 10 <| Cert.prune 3 10 <| Cert.prune 2 10 <| Cert.prune 7 10 <| Cert.prune 4 10 <| Cert.prune 1 10 <| Cert.prune 11 10 <| Cert.prune3 7 0 10 <| Cert.prune3 7 10 12 <| Cert.branch 5 [
Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 8 9 <| Cert.empty 8,
Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 4 9 <| Cert.prune 4 8 <| Cert.prune 11 4 <| Cert.prune 3 8 <| Cert.prune 1 6 <| Cert.prune3 2 0 5 <| Cert.prune 3 2 <| Cert.prune3 3 0 5 <| Cert.prune 8 3 <| Cert.prune 1 8 <| Cert.prune 6 1 <| Cert.prune 2 3 <| Cert.prune3 7 5 10 <| Cert.prune 4 7 <| Cert.prune 6 4 <| Cert.branch 6 [
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 7 3 <| Cert.prune 9 3 <| Cert.branch 3 [
Cert.prune 2 3 <| Cert.prune 11 2 <| Cert.prune 7 2 <| Cert.prune 1 7 <| Cert.prune 8 2 <| Cert.prune 9 1 <| Cert.prune3 9 0 2 <| Cert.empty 9,
Cert.prune 11 3 <| Cert.prune 8 3 <| Cert.prune 1 11 <| Cert.prune 2 3 <| Cert.prune3 9 6 8 <| Cert.empty 9],
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 7 2 <| Cert.prune 9 2 <| Cert.branch 2 [
Cert.prune 8 2 <| Cert.prune 9 8 <| Cert.prune 3 9 <| Cert.prune 11 3 <| Cert.prune 7 3 <| Cert.prune 1 7 <| Cert.prune3 12 1 7 <| Cert.empty 12,
Cert.prune 3 2 <| Cert.prune 11 2 <| Cert.prune 7 3 <| Cert.prune 8 2 <| Cert.prune 9 3 <| Cert.prune 1 9 <| Cert.prune3 7 0 2 <| Cert.empty 7]],
Cert.prune 6 5 <| Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 4 8 <| Cert.prune 4 9 <| Cert.prune 3 9 <| Cert.prune 1 6 <| Cert.prune3 2 0 5 <| Cert.prune 3 2 <| Cert.prune3 11 5 10 <| Cert.prune 3 11 <| Cert.prune 2 3 <| Cert.prune 9 2 <| Cert.prune 1 9 <| Cert.prune 8 9 <| Cert.prune 11 2 <| Cert.prune 4 11 <| Cert.prune 1 11 <| Cert.prune 3 8 <| Cert.prune 6 8 <| Cert.prune 7 3 <| Cert.prune3 2 0 11 <| Cert.empty 2]]])

theorem verified422RR : pass twelve[4] survivor4Rows
    (dropRow (dropRow (allowed twelve[4] sideC[2] sideC[2]) 0 5380) 0 5636) ac422RR = true := by decide +kernel

#print axioms verified422RR
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
