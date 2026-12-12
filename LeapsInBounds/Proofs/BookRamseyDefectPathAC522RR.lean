module
public import LeapsInBounds.Proofs.BookRamseyDefectPathTables68

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def ac522RR : Front :=
  Front.close (Cert.unary 2 <| Cert.unary 3 <| Cert.unary 4 <| Cert.unary 5 <| Cert.unary 8 <| Cert.unary 9 <| Cert.unary 10 <| Cert.unary 11 <| Cert.prune 0 12 <| Cert.prune 1 12 <| Cert.prune 6 12 <| Cert.prune 7 12 <| Cert.prune 5 10 <| Cert.prune 11 4 <| Cert.prune 5 11 <| Cert.prune 11 5 <| Cert.branch 4 [
Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 2 4 <| Cert.branch 6 [
Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 1 6 <| Cert.prune 7 0 <| Cert.prune 3 9 <| Cert.prune3 0 6 12 <| Cert.empty 0,
Cert.prune 3 6 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 0 6 <| Cert.prune 7 1 <| Cert.prune3 1 6 12 <| Cert.empty 1,
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 7 2 <| Cert.prune3 2 4 6 <| Cert.empty 2,
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 8 3 <| Cert.branch 5 [
Cert.prune 9 5 <| Cert.prune 7 5 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 8 5 <| Cert.prune 11 5 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 8 2 <| Cert.prune 0 2 <| Cert.prune 9 2 <| Cert.prune 3 8 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 8 0 <| Cert.prune 11 0 <| Cert.prune3 0 2 4 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.branch 8 [
Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 10 8 <| Cert.prune 3 10 <| Cert.prune 9 3 <| Cert.prune 11 3 <| Cert.prune 1 11 <| Cert.prune3 11 0 9 <| Cert.empty 11,
Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 10 8 <| Cert.prune 1 10 <| Cert.prune3 10 2 8 <| Cert.empty 10],
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 11 9 <| Cert.prune 3 11 <| Cert.prune 0 11 <| Cert.prune 1 11 <| Cert.prune 8 0 <| Cert.prune 10 0 <| Cert.prune3 4 0 2 <| Cert.empty 4],
Cert.prune 8 5 <| Cert.prune 7 5 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 9 5 <| Cert.prune 11 5 <| Cert.prune 0 7 <| Cert.prune 9 2 <| Cert.prune 1 7 <| Cert.prune 0 2 <| Cert.prune 8 2 <| Cert.prune3 9 5 7 <| Cert.empty 9,
Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 11 5 <| Cert.prune 7 5 <| Cert.prune 1 5 <| Cert.prune 3 5 <| Cert.prune 3 8 <| Cert.branch 7 [
Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 3 7 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 1 7 <| Cert.prune 9 2 <| Cert.prune3 0 7 12 <| Cert.empty 0,
Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 9 1 <| Cert.prune 8 1 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 0 2 <| Cert.prune3 1 7 12 <| Cert.empty 1,
Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune3 2 4 7 <| Cert.empty 2,
Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 9 2 <| Cert.prune 1 7 <| Cert.prune 8 2 <| Cert.prune 0 2 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 8 0 <| Cert.prune 11 0 <| Cert.prune3 0 2 4 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 10 0 <| Cert.prune 3 9 <| Cert.prune3 11 0 9 <| Cert.empty 11,
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune3 0 2 4 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 11 0 <| Cert.prune 3 8 <| Cert.prune3 10 0 8 <| Cert.empty 10]],
Cert.prune 11 5 <| Cert.prune 9 5 <| Cert.prune 8 5 <| Cert.prune 7 5 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 3 11 <| Cert.prune 0 2 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune3 11 5 7 <| Cert.empty 11,
Cert.prune 11 5 <| Cert.prune 9 5 <| Cert.prune 8 5 <| Cert.prune 3 11 <| Cert.prune 7 5 <| Cert.prune 3 8 <| Cert.prune3 2 4 5 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune 8 0 <| Cert.prune 2 8 <| Cert.prune3 10 5 11 <| Cert.prune 3 10 <| Cert.prune 8 10 <| Cert.prune 1 8 <| Cert.prune 0 10 <| Cert.prune 2 10 <| Cert.prune 3 8 <| Cert.prune3 3 5 8 <| Cert.empty 3,
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune3 10 5 11 <| Cert.prune 3 10 <| Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 8 1 <| Cert.prune 3 9 <| Cert.prune 8 10 <| Cert.prune 2 9 <| Cert.prune 2 10 <| Cert.prune 7 1 <| Cert.prune 3 8 <| Cert.prune 7 3 <| Cert.prune3 8 3 5 <| Cert.empty 8,
Cert.prune 2 11 <| Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 10 2 <| Cert.prune 9 2 <| Cert.prune3 10 5 11 <| Cert.prune 3 10 <| Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 1 10 <| Cert.prune 8 1 <| Cert.prune 3 9 <| Cert.prune 7 1 <| Cert.prune3 2 4 11 <| Cert.prune 7 2 <| Cert.prune 8 2 <| Cert.prune3 11 2 5 <| Cert.empty 11]],
Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 2 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 7 6 <| Cert.prune 5 7 <| Cert.prune3 8 6 12 <| Cert.branch 5 [
Cert.prune 9 5 <| Cert.prune 8 5 <| Cert.prune 11 5 <| Cert.prune3 8 5 6 <| Cert.empty 8,
Cert.prune 8 5 <| Cert.prune 9 5 <| Cert.prune 11 5 <| Cert.prune 3 9 <| Cert.branch 7 [
Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 3 7 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 10 8 <| Cert.prune 9 0 <| Cert.prune 1 3 <| Cert.prune 9 1 <| Cert.prune 11 9 <| Cert.prune 0 10 <| Cert.prune 11 0 <| Cert.prune 1 11 <| Cert.prune 3 1 <| Cert.prune 10 3 <| Cert.prune 2 10 <| Cert.prune 11 2 <| Cert.prune3 12 0 7 <| Cert.empty 12,
Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 8 1 <| Cert.prune 0 8 <| Cert.prune 10 8 <| Cert.prune 9 1 <| Cert.prune 11 0 <| Cert.prune 0 2 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 1 10 <| Cert.prune 11 1 <| Cert.prune 9 11 <| Cert.empty 9,
Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 9 3 <| Cert.prune 2 7 <| Cert.prune 1 7 <| Cert.prune 8 3 <| Cert.prune 1 3 <| Cert.prune3 2 4 7 <| Cert.empty 2,
Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 3 7 <| Cert.prune 9 2 <| Cert.prune 1 7 <| Cert.prune 0 2 <| Cert.prune 8 2 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 10 8 <| Cert.prune 3 10 <| Cert.prune 0 10 <| Cert.prune 1 10 <| Cert.prune 9 0 <| Cert.prune 11 0 <| Cert.prune3 4 0 2 <| Cert.empty 4,
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune3 0 2 4 <| Cert.prune 8 0 <| Cert.prune 11 0 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 9 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 11 <| Cert.prune3 10 0 8 <| Cert.empty 10,
Cert.prune 1 8 <| Cert.prune 10 8 <| Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune3 10 0 8 <| Cert.empty 10]]],
Cert.prune 11 5 <| Cert.prune 9 5 <| Cert.prune 8 5 <| Cert.prune 3 11 <| Cert.prune3 2 4 5 <| Cert.prune3 11 4 5 <| Cert.prune 2 11 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 8 0 <| Cert.prune 10 8 <| Cert.prune 1 8 <| Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 3 1 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.prune 10 2 <| Cert.prune 3 10 <| Cert.empty 3,
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune3 1 5 11 <| Cert.prune 9 1 <| Cert.prune 0 9 <| Cert.prune 10 0 <| Cert.prune 2 0 <| Cert.prune 7 2 <| Cert.prune 3 7 <| Cert.prune 10 1 <| Cert.prune 8 10 <| Cert.prune 1 7 <| Cert.prune 2 9 <| Cert.prune 8 2 <| Cert.prune3 7 0 2 <| Cert.empty 7]]],
Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 2 4 <| Cert.prune 5 8 <| Cert.branch 5 [
Cert.prune 9 5 <| Cert.prune 6 5 <| Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 11 5 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 7 5 <| Cert.prune3 8 4 6 <| Cert.empty 8,
Cert.prune 6 5 <| Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 7 5 <| Cert.prune 9 7 <| Cert.prune 0 7 <| Cert.prune 11 5 <| Cert.prune 1 7 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 11 7 <| Cert.prune 3 9 <| Cert.prune 9 3 <| Cert.prune3 8 4 6 <| Cert.empty 8,
Cert.prune 9 5 <| Cert.prune 3 5 <| Cert.prune 11 5 <| Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.branch 6 [
Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 2 6 <| Cert.prune 8 6 <| Cert.prune 9 0 <| Cert.prune 1 6 <| Cert.prune 7 0 <| Cert.prune 8 3 <| Cert.prune3 8 4 6 <| Cert.empty 8,
Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 8 6 <| Cert.prune 9 1 <| Cert.prune 0 6 <| Cert.prune 7 1 <| Cert.prune 8 3 <| Cert.prune3 8 4 6 <| Cert.empty 8,
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 8 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 8 3 <| Cert.prune3 2 4 6 <| Cert.empty 2,
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 8 6 <| Cert.prune 0 6 <| Cert.prune 3 8 <| Cert.prune 1 6 <| Cert.prune3 8 4 6 <| Cert.empty 8],
Cert.prune 11 5 <| Cert.prune 9 5 <| Cert.prune 6 5 <| Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 7 5 <| Cert.prune 9 7 <| Cert.empty 9,
Cert.prune 11 5 <| Cert.prune 9 5 <| Cert.prune 3 5 <| Cert.prune 3 11 <| Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune3 2 4 5 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune 8 0 <| Cert.prune3 7 5 11 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune3 9 5 11 <| Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune 7 1 <| Cert.prune 2 7 <| Cert.prune 3 1 <| Cert.prune 6 3 <| Cert.prune 8 6 <| Cert.prune 2 8 <| Cert.prune 10 2 <| Cert.prune 3 8 <| Cert.prune 1 3 <| Cert.prune 10 1 <| Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune3 8 2 4 <| Cert.empty 8,
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune3 3 5 11 <| Cert.prune 6 3 <| Cert.prune 8 6 <| Cert.prune 3 8 <| Cert.empty 3,
Cert.prune 2 11 <| Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 10 2 <| Cert.prune 9 2 <| Cert.prune3 2 4 11 <| Cert.prune 7 2 <| Cert.prune 3 7 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 1 9 <| Cert.prune 0 7 <| Cert.prune 0 9 <| Cert.prune 3 9 <| Cert.prune 6 2 <| Cert.prune 3 1 <| Cert.prune 6 3 <| Cert.prune 8 6 <| Cert.prune 0 6 <| Cert.prune 1 8 <| Cert.prune 10 1 <| Cert.prune 3 1 <| Cert.prune3 10 0 8 <| Cert.empty 10]],
Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 2 4 <| Cert.prune 5 8 <| Cert.prune 2 8 <| Cert.branch 5 [
Cert.prune 9 5 <| Cert.prune 7 5 <| Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 11 5 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 6 5 <| Cert.branch 6 [
Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 2 6 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 11 9 <| Cert.prune 8 0 <| Cert.prune 1 3 <| Cert.prune 8 1 <| Cert.prune 10 8 <| Cert.prune 0 11 <| Cert.prune 10 0 <| Cert.prune 1 10 <| Cert.prune 3 1 <| Cert.prune 11 3 <| Cert.prune 2 11 <| Cert.prune 10 2 <| Cert.prune3 12 0 6 <| Cert.empty 12,
Cert.prune 1 6 <| Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 9 1 <| Cert.prune 0 9 <| Cert.prune 11 9 <| Cert.prune 8 1 <| Cert.prune 10 0 <| Cert.prune 0 2 <| Cert.prune 8 0 <| Cert.prune 11 0 <| Cert.prune 1 11 <| Cert.prune 10 1 <| Cert.prune 8 10 <| Cert.empty 8,
Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 2 6 <| Cert.prune 8 3 <| Cert.prune 1 6 <| Cert.prune 9 3 <| Cert.prune 1 3 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 11 1 <| Cert.branch 11 [
Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune 9 11 <| Cert.prune 8 0 <| Cert.branch 0 [
Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 10 0 <| Cert.prune3 11 0 9 <| Cert.empty 11,
Cert.prune 10 0 <| Cert.prune 2 10 <| Cert.prune 8 2 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune3 11 1 9 <| Cert.empty 11],
Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune 8 0 <| Cert.prune 2 8 <| Cert.prune 1 8 <| Cert.prune 9 2 <| Cert.prune 9 11 <| Cert.prune 0 9 <| Cert.prune 1 9 <| Cert.prune 10 1 <| Cert.prune3 10 1 3 <| Cert.empty 10],
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 10 1 <| Cert.branch 10 [
Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 11 9 <| Cert.prune 2 11 <| Cert.prune 0 11 <| Cert.prune 2 10 <| Cert.prune 8 2 <| Cert.prune3 8 2 4 <| Cert.empty 8,
Cert.prune 2 10 <| Cert.prune 0 10 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 11 2 <| Cert.prune 9 0 <| Cert.prune 11 9 <| Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 8 0 <| Cert.prune3 11 1 3 <| Cert.empty 11]],
Cert.prune 2 6 <| Cert.prune 0 6 <| Cert.prune 8 2 <| Cert.prune 3 6 <| Cert.prune 1 6 <| Cert.prune 0 2 <| Cert.prune 9 2 <| Cert.prune3 3 5 6 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 11 9 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 8 2 <| Cert.prune 1 8 <| Cert.prune 0 2 <| Cert.prune 10 8 <| Cert.prune 1 10 <| Cert.prune 11 0 <| Cert.prune3 0 2 4 <| Cert.empty 0,
Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 0 2 <| Cert.prune 3 11 <| Cert.prune 10 3 <| Cert.prune 1 3 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 11 9 <| Cert.prune 0 11 <| Cert.prune 1 11 <| Cert.prune 8 0 <| Cert.prune 10 0 <| Cert.prune3 4 0 2 <| Cert.empty 4]],
Cert.prune 9 5 <| Cert.prune 3 5 <| Cert.prune 11 5 <| Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune 3 9 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 0 6 <| Cert.prune 3 6 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 1 6 <| Cert.prune 7 0 <| Cert.prune 9 2 <| Cert.prune3 0 6 12 <| Cert.empty 0,
Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 0 6 <| Cert.prune 7 1 <| Cert.prune 9 2 <| Cert.prune3 1 6 12 <| Cert.empty 1,
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 8 2 <| Cert.branch 7 [
Cert.prune 0 7 <| Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 9 0 <| Cert.prune 1 7 <| Cert.prune 8 0 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 1 3 <| Cert.prune3 0 7 12 <| Cert.empty 0,
Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 8 1 <| Cert.prune 0 7 <| Cert.prune 9 1 <| Cert.prune 9 3 <| Cert.prune3 1 7 12 <| Cert.empty 1,
Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 9 3 <| Cert.prune 1 7 <| Cert.prune 8 3 <| Cert.prune 1 3 <| Cert.prune 8 2 <| Cert.prune3 2 4 7 <| Cert.empty 2,
Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 3 7 <| Cert.prune 1 7 <| Cert.prune 9 3 <| Cert.branch 0 [
Cert.prune 8 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 9 0 <| Cert.prune 2 8 <| Cert.prune 9 2 <| Cert.prune 1 9 <| Cert.prune 3 9 <| Cert.prune 8 3 <| Cert.prune 1 8 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.prune3 10 1 8 <| Cert.prune 2 10 <| Cert.prune 3 10 <| Cert.prune 11 2 <| Cert.prune3 11 1 3 <| Cert.empty 11,
Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 2 8 <| Cert.prune3 2 0 4 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 9 3 <| Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 11 <| Cert.prune3 10 0 8 <| Cert.empty 10,
Cert.prune 1 8 <| Cert.prune 10 8 <| Cert.prune 3 10 <| Cert.prune 1 10 <| Cert.prune3 10 0 8 <| Cert.empty 10],
Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 2 0 <| Cert.prune3 2 0 4 <| Cert.prune 9 2 <| Cert.prune 1 9 <| Cert.prune 3 9 <| Cert.prune 11 9 <| Cert.prune 8 3 <| Cert.prune3 11 0 9 <| Cert.empty 11,
Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 8 0 <| Cert.prune 1 0 <| Cert.prune 2 9 <| Cert.prune3 2 0 4 <| Cert.prune 8 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune3 8 2 4 <| Cert.empty 8]],
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 9 2 <| Cert.prune 9 3 <| Cert.prune3 3 5 6 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 8 2 <| Cert.prune 1 7 <| Cert.prune 8 3 <| Cert.prune 0 2 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 8 2 <| Cert.prune 1 8 <| Cert.prune 0 2 <| Cert.prune 10 8 <| Cert.prune 1 10 <| Cert.prune 11 0 <| Cert.prune3 0 2 4 <| Cert.empty 0,
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 11 9 <| Cert.prune 1 11 <| Cert.prune 10 0 <| Cert.prune3 0 2 4 <| Cert.empty 0]],
Cert.prune 6 5 <| Cert.prune 3 6 <| Cert.prune 7 5 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 9 5 <| Cert.prune 0 6 <| Cert.prune 11 5 <| Cert.prune 1 6 <| Cert.prune 0 7 <| Cert.prune 2 6 <| Cert.prune 1 7 <| Cert.prune 8 6 <| Cert.prune 8 2 <| Cert.prune3 9 5 7 <| Cert.empty 9,
Cert.prune 11 5 <| Cert.prune 9 5 <| Cert.prune 3 5 <| Cert.prune 3 11 <| Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.prune3 2 4 5 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune 8 0 <| Cert.prune3 10 5 11 <| Cert.prune3 3 5 11 <| Cert.branch 8 [
Cert.prune 3 8 <| Cert.prune 2 8 <| Cert.prune 1 8 <| Cert.prune 7 3 <| Cert.prune 0 7 <| Cert.prune 10 8 <| Cert.prune 6 1 <| Cert.prune 9 2 <| Cert.prune3 10 4 8 <| Cert.empty 10,
Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.prune 10 8 <| Cert.prune 6 1 <| Cert.prune 7 1 <| Cert.prune 3 1 <| Cert.prune3 10 4 8 <| Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune 3 9 <| Cert.prune 1 9 <| Cert.prune 3 1 <| Cert.empty 3,
Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 10 1 <| Cert.prune 7 2 <| Cert.prune 9 2 <| Cert.prune3 2 4 8 <| Cert.empty 2],
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 2 11 <| Cert.prune 8 2 <| Cert.prune3 3 5 11 <| Cert.prune 7 3 <| Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 8 3 <| Cert.prune 9 2 <| Cert.prune3 1 5 11 <| Cert.prune 10 1 <| Cert.prune 8 1 <| Cert.prune 0 8 <| Cert.prune 6 0 <| Cert.prune 2 6 <| Cert.prune 2 8 <| Cert.empty 2,
Cert.prune 2 11 <| Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 10 2 <| Cert.prune 9 2 <| Cert.prune3 2 4 11 <| Cert.prune 6 2 <| Cert.prune 3 6 <| Cert.prune 8 2 <| Cert.prune 0 6 <| Cert.prune 7 2 <| Cert.prune 1 6 <| Cert.prune3 11 2 5 <| Cert.empty 11],
Cert.prune 11 5 <| Cert.prune 9 5 <| Cert.prune 6 5 <| Cert.prune 3 6 <| Cert.prune 7 5 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 0 7 <| Cert.prune 2 6 <| Cert.prune 1 7 <| Cert.prune 3 11 <| Cert.prune 8 6 <| Cert.prune 8 2 <| Cert.prune3 11 5 7 <| Cert.empty 11],
Cert.prune 9 4 <| Cert.prune 8 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 2 4 <| Cert.prune 5 9 <| Cert.prune 2 9 <| Cert.branch 6 [
Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 2 6 <| Cert.prune 8 0 <| Cert.prune 5 6 <| Cert.prune 9 0 <| Cert.prune 1 6 <| Cert.prune 7 0 <| Cert.prune 3 5 <| Cert.prune3 0 6 12 <| Cert.empty 0,
Cert.prune 3 6 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 8 1 <| Cert.prune 5 6 <| Cert.prune 9 1 <| Cert.prune 0 6 <| Cert.prune 7 1 <| Cert.prune 3 5 <| Cert.prune3 1 6 12 <| Cert.empty 1,
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 9 2 <| Cert.prune 3 5 <| Cert.prune3 2 4 6 <| Cert.empty 2,
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 8 3 <| Cert.branch 5 [
Cert.prune 8 5 <| Cert.prune 11 5 <| Cert.prune 7 5 <| Cert.prune 3 5 <| Cert.prune 3 8 <| Cert.branch 7 [
Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 1 7 <| Cert.prune 9 2 <| Cert.prune3 0 7 12 <| Cert.empty 0,
Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 9 1 <| Cert.prune 8 1 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 0 2 <| Cert.prune3 1 7 12 <| Cert.empty 1,
Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 1 7 <| Cert.prune 9 2 <| Cert.branch 0 [
Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 8 0 <| Cert.prune 2 9 <| Cert.prune 8 2 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 9 3 <| Cert.prune 1 9 <| Cert.prune 10 1 <| Cert.prune 11 1 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 3 10 <| Cert.prune 11 2 <| Cert.prune3 11 1 3 <| Cert.empty 11,
Cert.prune 10 2 <| Cert.prune 3 10 <| Cert.prune 11 2 <| Cert.prune3 10 1 3 <| Cert.empty 10],
Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 2 0 <| Cert.prune3 2 0 4 <| Cert.prune 8 2 <| Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 10 8 <| Cert.prune 9 3 <| Cert.prune3 10 0 8 <| Cert.empty 10,
Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 2 9 <| Cert.prune3 2 0 4 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.branch 8 [
Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 10 8 <| Cert.prune 3 10 <| Cert.prune 9 3 <| Cert.prune 11 3 <| Cert.prune 1 11 <| Cert.prune3 10 2 8 <| Cert.empty 10,
Cert.prune 1 8 <| Cert.prune 3 8 <| Cert.prune 10 8 <| Cert.prune 1 10 <| Cert.prune3 10 2 8 <| Cert.empty 10],
Cert.prune 8 0 <| Cert.prune 10 0 <| Cert.prune 11 0 <| Cert.prune 9 0 <| Cert.prune 1 0 <| Cert.prune 2 8 <| Cert.prune3 2 0 4 <| Cert.prune 9 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune3 9 2 4 <| Cert.empty 9],
Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 9 2 <| Cert.prune 1 7 <| Cert.prune 8 2 <| Cert.prune 0 2 <| Cert.prune 8 3 <| Cert.prune3 3 5 7 <| Cert.prune 9 3 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 10 8 <| Cert.prune 1 10 <| Cert.prune 11 0 <| Cert.prune3 0 2 4 <| Cert.empty 0,
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 9 2 <| Cert.prune 1 9 <| Cert.prune 0 2 <| Cert.prune 11 9 <| Cert.prune 1 11 <| Cert.prune 10 0 <| Cert.prune3 0 2 4 <| Cert.empty 0]],
Cert.prune 11 5 <| Cert.prune 8 5 <| Cert.prune 3 11 <| Cert.prune 7 5 <| Cert.prune3 11 4 5 <| Cert.prune 2 11 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 8 0 <| Cert.prune 3 8 <| Cert.prune 10 8 <| Cert.prune 1 8 <| Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune 2 8 <| Cert.prune 7 0 <| Cert.prune 1 3 <| Cert.prune 9 1 <| Cert.prune 10 1 <| Cert.prune 2 10 <| Cert.prune 7 2 <| Cert.prune 3 7 <| Cert.prune3 8 1 3 <| Cert.empty 8,
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune3 9 5 11 <| Cert.prune 2 9 <| Cert.prune 3 9 <| Cert.prune 10 2 <| Cert.prune 0 2 <| Cert.prune 0 9 <| Cert.empty 0],
Cert.prune 11 5 <| Cert.prune 7 5 <| Cert.prune 3 7 <| Cert.prune 8 5 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 9 7 <| Cert.prune 3 11 <| Cert.prune 9 2 <| Cert.prune3 11 4 5 <| Cert.prune 2 11 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 10 1 <| Cert.prune 0 11 <| Cert.prune 8 0 <| Cert.prune 2 8 <| Cert.prune3 10 5 11 <| Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune 2 10 <| Cert.prune 8 10 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 9 1 <| Cert.prune3 11 0 9 <| Cert.empty 11,
Cert.prune 0 11 <| Cert.prune 10 0 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 8 0 <| Cert.prune 1 11 <| Cert.prune 2 0 <| Cert.prune 8 1 <| Cert.prune 10 1 <| Cert.prune 9 2 <| Cert.prune 3 9 <| Cert.prune3 2 4 9 <| Cert.empty 2]],
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune3 8 6 12 <| Cert.branch 5 [
Cert.prune 8 5 <| Cert.prune 11 5 <| Cert.prune 7 5 <| Cert.branch 7 [
Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 10 8 <| Cert.prune 9 0 <| Cert.prune 1 3 <| Cert.prune 9 1 <| Cert.prune 11 9 <| Cert.prune 0 10 <| Cert.prune 11 0 <| Cert.prune 1 11 <| Cert.prune 3 1 <| Cert.prune 10 3 <| Cert.prune 2 10 <| Cert.prune 11 2 <| Cert.prune3 12 0 7 <| Cert.empty 12,
Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 8 1 <| Cert.prune 0 8 <| Cert.prune 10 8 <| Cert.prune 9 1 <| Cert.prune 11 0 <| Cert.prune 0 2 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune 1 10 <| Cert.prune 11 1 <| Cert.prune 9 11 <| Cert.empty 9,
Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 9 3 <| Cert.prune 1 7 <| Cert.prune 8 3 <| Cert.prune 1 3 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 11 1 <| Cert.branch 11 [
Cert.prune 0 11 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 10 8 <| Cert.prune 2 10 <| Cert.prune 0 10 <| Cert.prune 2 11 <| Cert.prune 9 2 <| Cert.prune3 9 2 4 <| Cert.empty 9,
Cert.prune 2 11 <| Cert.prune 0 11 <| Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 10 2 <| Cert.prune 8 0 <| Cert.prune 10 8 <| Cert.prune 1 10 <| Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune3 10 1 3 <| Cert.empty 10],
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 10 1 <| Cert.branch 10 [
Cert.prune 0 10 <| Cert.prune 2 10 <| Cert.prune 8 10 <| Cert.prune 9 0 <| Cert.branch 0 [
Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 11 0 <| Cert.prune3 10 0 8 <| Cert.empty 10,
Cert.prune 11 0 <| Cert.prune 2 11 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 9 1 <| Cert.prune3 10 1 8 <| Cert.empty 10],
Cert.prune 0 10 <| Cert.prune 2 10 <| Cert.prune 9 0 <| Cert.prune 2 9 <| Cert.prune 1 9 <| Cert.prune 8 2 <| Cert.prune 8 10 <| Cert.prune 0 8 <| Cert.prune 1 8 <| Cert.prune 11 1 <| Cert.prune3 11 1 3 <| Cert.empty 11]],
Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 9 2 <| Cert.prune 3 7 <| Cert.prune 1 7 <| Cert.prune 0 2 <| Cert.prune 8 2 <| Cert.prune3 3 5 7 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 10 8 <| Cert.branch 2 [
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 2 <| Cert.prune 3 10 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 10 8 <| Cert.prune 0 10 <| Cert.prune 1 10 <| Cert.prune 9 0 <| Cert.prune 11 0 <| Cert.prune3 4 0 2 <| Cert.empty 4,
Cert.prune 11 2 <| Cert.prune 10 2 <| Cert.prune 9 2 <| Cert.prune 1 9 <| Cert.prune 0 2 <| Cert.prune 11 9 <| Cert.prune 1 11 <| Cert.prune 10 0 <| Cert.prune3 0 2 4 <| Cert.empty 0]],
Cert.prune 7 5 <| Cert.prune 8 5 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 11 5 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 9 7 <| Cert.prune 11 7 <| Cert.prune 9 2 <| Cert.prune3 8 5 6 <| Cert.empty 8,
Cert.prune 11 5 <| Cert.prune 8 5 <| Cert.prune 7 5 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 3 7 <| Cert.prune 3 11 <| Cert.prune 9 7 <| Cert.prune 9 2 <| Cert.prune3 11 4 5 <| Cert.empty 11]],
Cert.prune 9 4 <| Cert.prune 8 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 2 4 <| Cert.prune 5 9 <| Cert.branch 6 [
Cert.prune 3 6 <| Cert.prune 8 6 <| Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 5 8 <| Cert.prune 3 8 <| Cert.prune 8 3 <| Cert.branch 5 [
Cert.prune 7 5 <| Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 11 5 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune3 9 4 7 <| Cert.empty 9,
Cert.prune 11 5 <| Cert.prune 3 11 <| Cert.prune 7 5 <| Cert.prune3 11 4 5 <| Cert.prune 2 11 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 9 1 <| Cert.prune 10 1 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 10 8 <| Cert.prune 7 1 <| Cert.prune 2 10 <| Cert.prune3 9 4 11 <| Cert.empty 9,
Cert.prune 0 11 <| Cert.prune 1 11 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune3 9 4 11 <| Cert.empty 9]],
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 0 6 <| Cert.prune 8 0 <| Cert.prune 5 6 <| Cert.prune 9 0 <| Cert.prune 1 6 <| Cert.prune 7 0 <| Cert.prune 8 2 <| Cert.prune3 0 6 12 <| Cert.empty 0,
Cert.prune 3 6 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 8 1 <| Cert.prune 5 6 <| Cert.prune 9 1 <| Cert.prune 0 6 <| Cert.prune 7 1 <| Cert.prune 8 2 <| Cert.prune3 1 6 12 <| Cert.empty 1,
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 5 6 <| Cert.prune 8 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.branch 5 [
Cert.prune 7 5 <| Cert.prune 3 7 <| Cert.prune 8 5 <| Cert.prune 2 7 <| Cert.prune 11 5 <| Cert.prune 0 7 <| Cert.prune 9 3 <| Cert.prune 1 7 <| Cert.prune 8 3 <| Cert.prune 1 3 <| Cert.prune3 9 4 7 <| Cert.empty 9,
Cert.prune 8 5 <| Cert.prune 11 5 <| Cert.prune 2 8 <| Cert.prune 7 5 <| Cert.prune3 8 5 6 <| Cert.prune 3 8 <| Cert.prune 1 8 <| Cert.prune 0 8 <| Cert.prune 7 3 <| Cert.prune 9 7 <| Cert.prune 9 3 <| Cert.empty 9,
Cert.prune 11 5 <| Cert.prune 8 5 <| Cert.prune 3 11 <| Cert.prune 7 5 <| Cert.prune3 2 4 5 <| Cert.prune3 11 4 5 <| Cert.prune 2 11 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 8 0 <| Cert.prune 10 8 <| Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune 3 8 <| Cert.prune 7 0 <| Cert.prune 3 1 <| Cert.prune 7 3 <| Cert.prune 9 7 <| Cert.prune 2 9 <| Cert.prune 1 9 <| Cert.prune 3 1 <| Cert.prune 10 3 <| Cert.prune3 9 2 4 <| Cert.empty 9,
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune3 9 4 11 <| Cert.prune 0 9 <| Cert.prune 10 0 <| Cert.prune 7 9 <| Cert.prune 3 7 <| Cert.prune 2 0 <| Cert.prune 2 9 <| Cert.prune 8 2 <| Cert.prune 1 8 <| Cert.prune 10 1 <| Cert.prune 7 1 <| Cert.prune 2 7 <| Cert.prune 8 0 <| Cert.prune3 7 0 4 <| Cert.empty 7]],
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 5 6 <| Cert.prune 8 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 8 2 <| Cert.branch 5 [
Cert.prune 7 5 <| Cert.prune 3 5 <| Cert.prune 11 5 <| Cert.prune 2 7 <| Cert.prune 8 5 <| Cert.prune 0 7 <| Cert.prune 9 2 <| Cert.prune 1 7 <| Cert.prune 0 2 <| Cert.prune3 9 4 7 <| Cert.empty 9,
Cert.prune 3 5 <| Cert.prune 8 5 <| Cert.prune 11 5 <| Cert.prune 7 5 <| Cert.prune3 3 5 6 <| Cert.empty 3,
Cert.prune 11 5 <| Cert.prune 3 5 <| Cert.prune 8 5 <| Cert.prune 7 5 <| Cert.prune3 3 5 6 <| Cert.prune 7 3 <| Cert.prune 9 3 <| Cert.prune 9 7 <| Cert.empty 9]],
Cert.prune 8 4 <| Cert.prune 9 4 <| Cert.prune 6 4 <| Cert.prune 7 4 <| Cert.prune 2 4 <| Cert.prune 5 8 <| Cert.prune 5 9 <| Cert.prune 3 5 <| Cert.prune 2 8 <| Cert.prune 2 9 <| Cert.branch 5 [
Cert.prune 11 5 <| Cert.prune 3 5 <| Cert.prune 6 5 <| Cert.prune 7 5 <| Cert.branch 6 [
Cert.prune 2 6 <| Cert.prune 0 6 <| Cert.prune 3 6 <| Cert.prune 8 0 <| Cert.prune 9 0 <| Cert.prune 1 6 <| Cert.prune 7 2 <| Cert.prune 3 7 <| Cert.prune 1 7 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 1 3 <| Cert.prune3 0 6 12 <| Cert.empty 0,
Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 8 1 <| Cert.prune 9 1 <| Cert.prune 0 6 <| Cert.prune 7 2 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune3 1 6 12 <| Cert.empty 1,
Cert.prune 3 6 <| Cert.prune 2 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 8 2 <| Cert.branch 7 [
Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 2 7 <| Cert.prune 9 0 <| Cert.prune 1 7 <| Cert.prune 8 0 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.prune 1 3 <| Cert.prune3 0 7 12 <| Cert.empty 0,
Cert.prune 1 7 <| Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 8 1 <| Cert.prune 0 7 <| Cert.prune 9 1 <| Cert.prune 9 3 <| Cert.prune3 1 7 12 <| Cert.empty 1,
Cert.prune 3 7 <| Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 9 3 <| Cert.prune 1 7 <| Cert.prune 8 3 <| Cert.prune 1 3 <| Cert.prune3 0 6 7 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 11 1 <| Cert.prune3 10 3 4 <| Cert.prune 0 10 <| Cert.prune 1 10 <| Cert.prune 8 10 <| Cert.prune 2 10 <| Cert.prune 0 8 <| Cert.prune 11 0 <| Cert.prune 2 11 <| Cert.prune 9 0 <| Cert.prune3 8 3 10 <| Cert.empty 8,
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune 10 1 <| Cert.branch 10 [
Cert.prune 0 10 <| Cert.prune 2 10 <| Cert.prune 9 0 <| Cert.branch 0 [
Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 2 8 <| Cert.prune 11 0 <| Cert.prune3 10 0 8 <| Cert.empty 10,
Cert.prune 11 0 <| Cert.prune 1 0 <| Cert.prune 2 11 <| Cert.prune 8 0 <| Cert.prune3 9 3 11 <| Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune 8 1 <| Cert.prune3 8 1 3 <| Cert.empty 8],
Cert.prune 2 10 <| Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune 11 0 <| Cert.prune 9 11 <| Cert.empty 9]],
Cert.prune 2 7 <| Cert.prune 0 7 <| Cert.prune 3 7 <| Cert.prune 1 7 <| Cert.prune3 3 5 7 <| Cert.prune 9 3 <| Cert.prune 8 3 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune3 10 3 5 <| Cert.prune 1 10 <| Cert.branch 10 [
Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 2 9 <| Cert.prune 2 10 <| Cert.prune 8 2 <| Cert.prune 8 10 <| Cert.prune 0 8 <| Cert.prune 1 8 <| Cert.prune 11 1 <| Cert.prune3 4 0 2 <| Cert.empty 4,
Cert.prune 2 10 <| Cert.prune 11 2 <| Cert.prune 0 10 <| Cert.prune 0 11 <| Cert.prune 1 11 <| Cert.prune 8 0 <| Cert.prune 8 2 <| Cert.prune 1 8 <| Cert.prune 9 1 <| Cert.prune3 4 0 2 <| Cert.empty 4],
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune3 1 3 5 <| Cert.branch 2 [
Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune3 0 2 4 <| Cert.empty 0,
Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 8 <| Cert.prune 0 11 <| Cert.empty 0,
Cert.prune 9 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 9 <| Cert.prune 1 10 <| Cert.prune 0 11 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune3 4 0 2 <| Cert.empty 4]]],
Cert.prune 2 6 <| Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 7 2 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 9 2 <| Cert.prune3 3 5 6 <| Cert.prune 8 3 <| Cert.prune 9 3 <| Cert.branch 3 [
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune3 1 3 5 <| Cert.branch 2 [
Cert.prune 8 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 8 <| Cert.prune 1 11 <| Cert.prune 0 10 <| Cert.prune 9 0 <| Cert.prune 1 8 <| Cert.prune3 4 0 2 <| Cert.empty 4,
Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 8 <| Cert.prune 0 11 <| Cert.empty 0,
Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune3 0 2 4 <| Cert.empty 0],
Cert.prune 10 3 <| Cert.prune 11 3 <| Cert.prune 1 3 <| Cert.prune3 1 3 5 <| Cert.branch 2 [
Cert.prune 8 2 <| Cert.prune 0 8 <| Cert.prune 11 0 <| Cert.prune 9 2 <| Cert.prune 9 11 <| Cert.prune 1 9 <| Cert.prune 0 9 <| Cert.prune 1 8 <| Cert.prune 10 1 <| Cert.prune3 4 0 2 <| Cert.empty 4,
Cert.prune 8 2 <| Cert.prune 9 2 <| Cert.prune 0 8 <| Cert.prune 1 9 <| Cert.prune 0 9 <| Cert.prune 10 0 <| Cert.prune 10 2 <| Cert.prune 1 10 <| Cert.prune 11 1 <| Cert.prune3 4 0 2 <| Cert.empty 4,
Cert.prune 10 2 <| Cert.prune 11 2 <| Cert.prune 0 10 <| Cert.prune 1 10 <| Cert.prune 0 11 <| Cert.prune 8 0 <| Cert.prune 8 2 <| Cert.prune 1 8 <| Cert.prune 9 1 <| Cert.prune3 4 0 2 <| Cert.empty 4]]],
Cert.prune 11 5 <| Cert.prune 7 5 <| Cert.prune 3 7 <| Cert.prune 0 7 <| Cert.prune 1 7 <| Cert.prune 2 7 <| Cert.prune 6 5 <| Cert.prune 9 7 <| Cert.prune 3 11 <| Cert.prune 9 2 <| Cert.prune3 11 4 5 <| Cert.prune 2 11 <| Cert.prune 8 2 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 10 1 <| Cert.prune 8 0 <| Cert.prune3 9 5 11 <| Cert.prune 1 9 <| Cert.prune 8 1 <| Cert.prune 2 8 <| Cert.prune 3 8 <| Cert.prune 6 1 <| Cert.prune 9 2 <| Cert.prune3 2 4 8 <| Cert.empty 2,
Cert.prune 0 11 <| Cert.prune 1 11 <| Cert.prune 10 0 <| Cert.prune 9 0 <| Cert.prune 1 9 <| Cert.prune 8 1 <| Cert.prune 3 8 <| Cert.prune 10 1 <| Cert.prune 6 1 <| Cert.prune3 9 1 11 <| Cert.empty 9],
Cert.prune 11 5 <| Cert.prune 6 5 <| Cert.prune 3 6 <| Cert.prune 0 6 <| Cert.prune 1 6 <| Cert.prune 2 6 <| Cert.prune 7 5 <| Cert.prune 8 6 <| Cert.prune 3 11 <| Cert.prune 8 2 <| Cert.prune3 11 4 5 <| Cert.prune 2 11 <| Cert.branch 11 [
Cert.prune 1 11 <| Cert.prune 0 11 <| Cert.prune 10 1 <| Cert.prune 8 0 <| Cert.prune 1 8 <| Cert.prune 9 1 <| Cert.prune 7 1 <| Cert.prune 3 1 <| Cert.prune3 9 5 11 <| Cert.empty 9,
Cert.prune 0 11 <| Cert.prune 1 11 <| Cert.prune 9 0 <| Cert.prune 10 0 <| Cert.prune3 9 5 11 <| Cert.empty 9]]])

theorem verified522RR : pass twelve[5] [[6404, 5664, 1609, 2452, 584, 386, 4372, 4648, 1129, 2198, 262, 521, 195], [5636, 4896, 2441, 1236, 776, 2114, 4392, 4620, 1110, 2195, 265, 548, 195], [7172, 4880, 2441, 1636, 194, 776, 4376, 4628, 1126, 2218, 265, 517, 195], [5636, 6416, 1225, 2852, 578, 392, 4372, 4644, 1130, 2201, 261, 522, 195], [5636, 6416, 2441, 1636, 578, 392, 4376, 4644, 1126, 2201, 265, 518, 195], [5380, 6664, 2641, 1442, 388, 584, 4388, 6168, 601, 1318, 521, 134, 195], [6660, 4872, 1425, 1250, 580, 2312, 4376, 6156, 614, 1299, 524, 161, 195], [5380, 6408, 2705, 1634, 324, 648, 4376, 5156, 595, 2348, 137, 518, 195], [5636, 6408, 2449, 1634, 580, 392, 4376, 5156, 614, 2329, 137, 518, 195], [5636, 5384, 2449, 2722, 580, 328, 4400, 5132, 614, 2329, 131, 524, 195], [6404, 5640, 1617, 2466, 388, 584, 4388, 4632, 1113, 2214, 262, 521, 195], [5636, 6408, 2449, 1634, 580, 392, 4376, 4644, 1126, 2201, 265, 518, 195]]
    (dropRow (dropRow (allowed twelve[5] sideD[2] sideD[2]) 0 6404) 0 5636) ac522RR = true := by decide +kernel

#print axioms verified522RR
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
