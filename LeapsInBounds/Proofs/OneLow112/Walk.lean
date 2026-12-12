module
public import LeapsInBounds.Proofs.OneLow112.Prefix
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Prefix
open LeapsInBounds.Proofs.BookRamseyOneLow112
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def walk28 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : ℕ) : Bool :=
  guardStep (decide (x6 + (x12 + (x17 + (x21 + (x24 + (x26 + (x27 + (0))))))) = 3) &&
    decide (x0 + (x5 + (x6 + (x11 + (x12 + (x27 + (0)))))) + 8 ≤ 10) &&
    decide (x1 + (x5 + (x6 + (x16 + (x17 + (x27 + (0)))))) + 8 ≤ 12) &&
    decide (x2 + (x5 + (x6 + (x20 + (x21 + (x27 + (0)))))) + 8 ≤ 13) &&
    decide (x3 + (x5 + (x6 + (x23 + (x24 + (x27 + (0)))))) + 8 ≤ 12) &&
    decide (x4 + (x5 + (x6 + (x25 + (x26 + (x27 + (0)))))) + 8 ≤ 10) &&
    decide (x7 + (x11 + (x12 + (x16 + (x17 + (x27 + (0)))))) + 8 ≤ 13) &&
    decide (x8 + (x11 + (x12 + (x20 + (x21 + (x27 + (0)))))) + 8 ≤ 14) &&
    decide (x9 + (x11 + (x12 + (x23 + (x24 + (x27 + (0)))))) + 8 ≤ 14) &&
    decide (x10 + (x11 + (x12 + (x25 + (x26 + (x27 + (0)))))) + 8 ≤ 12) &&
    decide (x13 + (x16 + (x17 + (x20 + (x21 + (x27 + (0)))))) + 8 ≤ 14) &&
    decide (x14 + (x16 + (x17 + (x23 + (x24 + (x27 + (0)))))) + 8 ≤ 14) &&
    decide (x15 + (x16 + (x17 + (x25 + (x26 + (x27 + (0)))))) + 8 ≤ 13) &&
    decide (x18 + (x20 + (x21 + (x23 + (x24 + (x27 + (0)))))) + 8 ≤ 13) &&
    decide (x19 + (x20 + (x21 + (x25 + (x26 + (x27 + (0)))))) + 8 ≤ 12) &&
    decide (x22 + (x23 + (x24 + (x25 + (x26 + (x27 + (0)))))) + 8 ≤ 10) &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x7,x8,x9,x10,x11,x12,x0,x13,x14,x15,x16,x17,x1,x18,x19,x20,x21,x2,x22,x23,x24,x3,x25,x26,x4,x27,x5,x6] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x13,x14,x15,x16,x17,x1,x7,x18,x19,x20,x21,x2,x8,x22,x23,x24,x3,x9,x25,x26,x4,x10,x27,x5,x11,x6,x12,x0] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x18,x19,x20,x21,x2,x8,x13,x22,x23,x24,x3,x9,x14,x25,x26,x4,x10,x15,x27,x5,x11,x16,x6,x12,x17,x0,x1,x7] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x22,x23,x24,x3,x9,x14,x18,x25,x26,x4,x10,x15,x19,x27,x5,x11,x16,x20,x6,x12,x17,x21,x0,x1,x2,x7,x8,x13] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x25,x26,x4,x10,x15,x19,x22,x27,x5,x11,x16,x20,x23,x6,x12,x17,x21,x24,x0,x1,x2,x3,x7,x8,x9,x13,x14,x18] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x27,x5,x11,x16,x20,x23,x25,x6,x12,x17,x21,x24,x26,x0,x1,x2,x3,x4,x7,x8,x9,x10,x13,x14,x15,x18,x19,x22] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x6,x12,x17,x21,x24,x26,x27,x0,x1,x2,x3,x4,x5,x7,x8,x9,x10,x11,x13,x14,x15,x16,x18,x19,x20,x22,x23,x25] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x6,x5,x4,x3,x2,x1,x0,x27,x26,x24,x21,x17,x12,x25,x23,x20,x16,x11,x22,x19,x15,x10,x18,x14,x9,x13,x8,x7] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x0,x12,x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,x27,x26,x24,x21,x17,x25,x23,x20,x16,x22,x19,x15,x18,x14,x13] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x7,x1,x17,x16,x15,x14,x13,x0,x12,x11,x10,x9,x8,x6,x5,x4,x3,x2,x27,x26,x24,x21,x25,x23,x20,x22,x19,x18] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x13,x8,x2,x21,x20,x19,x18,x7,x1,x17,x16,x15,x14,x0,x12,x11,x10,x9,x6,x5,x4,x3,x27,x26,x24,x25,x23,x22] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x18,x14,x9,x3,x24,x23,x22,x13,x8,x2,x21,x20,x19,x7,x1,x17,x16,x15,x0,x12,x11,x10,x6,x5,x4,x27,x26,x25] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x22,x19,x15,x10,x4,x26,x25,x18,x14,x9,x3,x24,x23,x13,x8,x2,x21,x20,x7,x1,x17,x16,x0,x12,x11,x6,x5,x27] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x25,x23,x20,x16,x11,x5,x27,x22,x19,x15,x10,x4,x26,x18,x14,x9,x3,x24,x13,x8,x2,x21,x7,x1,x17,x0,x12,x6] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27] [x27,x26,x24,x21,x17,x12,x6,x25,x23,x20,x16,x11,x5,x22,x19,x15,x10,x4,x18,x14,x9,x3,x13,x8,x2,x7,x1,x0]) <|
  survTree.contains [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27]

def walk27 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : ℕ) : Bool :=
  guardStep (decide (x0 + (x4 + (x6 + (x10 + (x12 + (x26 + (0)))))) + 8 ≤ 12) &&
    decide (x1 + (x4 + (x6 + (x15 + (x17 + (x26 + (0)))))) + 8 ≤ 14) &&
    decide (x2 + (x4 + (x6 + (x19 + (x21 + (x26 + (0)))))) + 8 ≤ 14) &&
    decide (x3 + (x4 + (x6 + (x22 + (x24 + (x26 + (0)))))) + 8 ≤ 13) &&
    decide (x7 + (x10 + (x12 + (x15 + (x17 + (x26 + (0)))))) + 8 ≤ 14) &&
    decide (x8 + (x10 + (x12 + (x19 + (x21 + (x26 + (0)))))) + 8 ≤ 14) &&
    decide (x9 + (x10 + (x12 + (x22 + (x24 + (x26 + (0)))))) + 8 ≤ 14) &&
    decide (x13 + (x15 + (x17 + (x19 + (x21 + (x26 + (0)))))) + 8 ≤ 14) &&
    decide (x14 + (x15 + (x17 + (x22 + (x24 + (x26 + (0)))))) + 8 ≤ 14) &&
    decide (x18 + (x19 + (x21 + (x22 + (x24 + (x26 + (0)))))) + 8 ≤ 12) &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24] [x7,x8,x9,x10,x11,x12,x0,x13,x14,x15,x16,x17,x1,x18,x19,x20,x21,x2,x22,x23,x24,x3,x25,x26,x4] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21] [x13,x14,x15,x16,x17,x1,x7,x18,x19,x20,x21,x2,x8,x22,x23,x24,x3,x9,x25,x26,x4,x10] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] [x18,x19,x20,x21,x2,x8,x13,x22,x23,x24,x3,x9,x14,x25,x26,x4,x10,x15] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] [x22,x23,x24,x3,x9,x14,x18,x25,x26,x4,x10,x15,x19] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6] [x25,x26,x4,x10,x15,x19,x22] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5] [x6,x12,x17,x21,x24,x26] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26] [x22,x19,x15,x10,x4,x26,x25,x18,x14,x9,x3,x24,x23,x13,x8,x2,x21,x20,x7,x1,x17,x16,x0,x12,x11,x6,x5] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5] [x25,x23,x20,x16,x11,x5]) <|
  last (x5 + (x11 + (x16 + (x20 + (x23 + (x25 + (0))))))) 1 (walk28 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26)

def walk26 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 : ℕ) : Bool :=
  guardStep (decide (x0 + (x4 + (x5 + (x10 + (x11 + (x25 + (0)))))) + 8 ≤ 13) &&
    decide (x1 + (x4 + (x5 + (x15 + (x16 + (x25 + (0)))))) + 8 ≤ 14) &&
    decide (x2 + (x4 + (x5 + (x19 + (x20 + (x25 + (0)))))) + 8 ≤ 14) &&
    decide (x3 + (x4 + (x5 + (x22 + (x23 + (x25 + (0)))))) + 8 ≤ 12) &&
    decide (x7 + (x10 + (x11 + (x15 + (x16 + (x25 + (0)))))) + 8 ≤ 14) &&
    decide (x8 + (x10 + (x11 + (x19 + (x20 + (x25 + (0)))))) + 8 ≤ 14) &&
    decide (x9 + (x10 + (x11 + (x22 + (x23 + (x25 + (0)))))) + 8 ≤ 13) &&
    decide (x13 + (x15 + (x16 + (x19 + (x20 + (x25 + (0)))))) + 8 ≤ 13) &&
    decide (x14 + (x15 + (x16 + (x22 + (x23 + (x25 + (0)))))) + 8 ≤ 12) &&
    decide (x18 + (x19 + (x20 + (x22 + (x23 + (x25 + (0)))))) + 8 ≤ 10)) <|
  last (x4 + (x10 + (x15 + (x19 + (x22 + (x25 + (0))))))) 2 (walk27 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25)

def walk25 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : ℕ) : Bool :=
  guardStep (decide (x0 + (x3 + (x6 + (x9 + (x12 + (x24 + (0)))))) + 8 ≤ 13) &&
    decide (x1 + (x3 + (x6 + (x14 + (x17 + (x24 + (0)))))) + 8 ≤ 14) &&
    decide (x2 + (x3 + (x6 + (x18 + (x21 + (x24 + (0)))))) + 8 ≤ 14) &&
    decide (x7 + (x9 + (x12 + (x14 + (x17 + (x24 + (0)))))) + 8 ≤ 14) &&
    decide (x8 + (x9 + (x12 + (x18 + (x21 + (x24 + (0)))))) + 8 ≤ 14) &&
    decide (x13 + (x14 + (x17 + (x18 + (x21 + (x24 + (0)))))) + 8 ≤ 13) &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21] [x7,x8,x9,x10,x11,x12,x0,x13,x14,x15,x16,x17,x1,x18,x19,x20,x21,x2,x22,x23,x24,x3] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] [x13,x14,x15,x16,x17,x1,x7,x18,x19,x20,x21,x2,x8,x22,x23,x24,x3,x9] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] [x18,x19,x20,x21,x2,x8,x13,x22,x23,x24,x3,x9,x14] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6] [x22,x23,x24,x3,x9,x14,x18] &&
    lexLeNatList [x0,x1,x2,x3,x4] [x6,x12,x17,x21,x24] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24] [x18,x14,x9,x3,x24,x23,x22,x13,x8,x2,x21,x20,x19,x7,x1,x17,x16,x15,x0,x12,x11,x10,x6,x5,x4] &&
    lexLeNatList [x0,x1,x2,x3,x4] [x22,x19,x15,x10,x4]) <|
  advance (x4 + (x10 + (x15 + (x19 + (x22 + (0)))))) (x5 + (x11 + (x16 + (x20 + (x23 + (0)))))) 1 (walk26 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24)

def walk24 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : ℕ) : Bool :=
  guardStep (decide (x0 + (x3 + (x5 + (x9 + (x11 + (x23 + (0)))))) + 8 ≤ 14) &&
    decide (x1 + (x3 + (x5 + (x14 + (x16 + (x23 + (0)))))) + 8 ≤ 14) &&
    decide (x2 + (x3 + (x5 + (x18 + (x20 + (x23 + (0)))))) + 8 ≤ 14) &&
    decide (x7 + (x9 + (x11 + (x14 + (x16 + (x23 + (0)))))) + 8 ≤ 14) &&
    decide (x8 + (x9 + (x11 + (x18 + (x20 + (x23 + (0)))))) + 8 ≤ 14) &&
    decide (x13 + (x14 + (x16 + (x18 + (x20 + (x23 + (0)))))) + 8 ≤ 12)) <|
  last (x3 + (x9 + (x14 + (x18 + (x22 + (x23 + (0))))))) 3 (walk25 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23)

def walk23 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 : ℕ) : Bool :=
  guardStep (decide (x0 + (x3 + (x4 + (x9 + (x10 + (x22 + (0)))))) + 8 ≤ 14) &&
    decide (x1 + (x3 + (x4 + (x14 + (x15 + (x22 + (0)))))) + 8 ≤ 14) &&
    decide (x2 + (x3 + (x4 + (x18 + (x19 + (x22 + (0)))))) + 8 ≤ 13) &&
    decide (x7 + (x9 + (x10 + (x14 + (x15 + (x22 + (0)))))) + 8 ≤ 13) &&
    decide (x8 + (x9 + (x10 + (x18 + (x19 + (x22 + (0)))))) + 8 ≤ 12) &&
    decide (x13 + (x14 + (x15 + (x18 + (x19 + (x22 + (0)))))) + 8 ≤ 10)) <|
  advance (x3 + (x9 + (x14 + (x18 + (x22 + (0)))))) (x5 + (x11 + (x16 + (x20 + (0))))) 2 (walk24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22)

def walk22 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 : ℕ) : Bool :=
  guardStep (decide (x0 + (x2 + (x6 + (x8 + (x12 + (x21 + (0)))))) + 8 ≤ 12) &&
    decide (x1 + (x2 + (x6 + (x13 + (x17 + (x21 + (0)))))) + 8 ≤ 13) &&
    decide (x7 + (x8 + (x12 + (x13 + (x17 + (x21 + (0)))))) + 8 ≤ 12) &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] [x7,x8,x9,x10,x11,x12,x0,x13,x14,x15,x16,x17,x1,x18,x19,x20,x21,x2] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] [x13,x14,x15,x16,x17,x1,x7,x18,x19,x20,x21,x2,x8] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6] [x18,x19,x20,x21,x2,x8,x13] &&
    lexLeNatList [x0,x1,x2,x3] [x6,x12,x17,x21] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21] [x13,x8,x2,x21,x20,x19,x18,x7,x1,x17,x16,x15,x14,x0,x12,x11,x10,x9,x6,x5,x4,x3] &&
    lexLeNatList [x0,x1,x2,x3] [x18,x14,x9,x3]) <|
  advance (x3 + (x9 + (x14 + (x18 + (0))))) (x4 + (x10 + (x15 + (x19 + (0))))) 1 (walk23 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21)

def walk21 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 : ℕ) : Bool :=
  guardStep (decide (x0 + (x2 + (x5 + (x8 + (x11 + (x20 + (0)))))) + 8 ≤ 14) &&
    decide (x1 + (x2 + (x5 + (x13 + (x16 + (x20 + (0)))))) + 8 ≤ 14) &&
    decide (x7 + (x8 + (x11 + (x13 + (x16 + (x20 + (0)))))) + 8 ≤ 13)) <|
  last (x2 + (x8 + (x13 + (x18 + (x19 + (x20 + (0))))))) 3 (walk22 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20)

def walk20 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 : ℕ) : Bool :=
  guardStep (decide (x0 + (x2 + (x4 + (x8 + (x10 + (x19 + (0)))))) + 8 ≤ 14) &&
    decide (x1 + (x2 + (x4 + (x13 + (x15 + (x19 + (0)))))) + 8 ≤ 14) &&
    decide (x7 + (x8 + (x10 + (x13 + (x15 + (x19 + (0)))))) + 8 ≤ 12)) <|
  advance (x2 + (x8 + (x13 + (x18 + (x19 + (0)))))) (x5 + (x11 + (x16 + (0)))) 3 (walk21 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19)

def walk19 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : ℕ) : Bool :=
  guardStep (decide (x0 + (x2 + (x3 + (x8 + (x9 + (x18 + (0)))))) + 8 ≤ 13) &&
    decide (x1 + (x2 + (x3 + (x13 + (x14 + (x18 + (0)))))) + 8 ≤ 12) &&
    decide (x7 + (x8 + (x9 + (x13 + (x14 + (x18 + (0)))))) + 8 ≤ 10)) <|
  advance (x2 + (x8 + (x13 + (x18 + (0))))) (x4 + (x10 + (x15 + (0)))) 2 (walk20 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18)

def walk18 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : ℕ) : Bool :=
  guardStep (decide (x0 + (x1 + (x6 + (x7 + (x12 + (x17 + (0)))))) + 8 ≤ 10) &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] [x7,x8,x9,x10,x11,x12,x0,x13,x14,x15,x16,x17,x1] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6] [x13,x14,x15,x16,x17,x1,x7] &&
    lexLeNatList [x0,x1,x2] [x6,x12,x17] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] [x7,x1,x17,x16,x15,x14,x13,x0,x12,x11,x10,x9,x8,x6,x5,x4,x3,x2] &&
    lexLeNatList [x0,x1,x2] [x13,x8,x2]) <|
  advance (x2 + (x8 + (x13 + (0)))) (x3 + (x9 + (x14 + (0)))) 1 (walk19 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17)

def walk17 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : ℕ) : Bool :=
  guardStep (decide (x0 + (x1 + (x5 + (x7 + (x11 + (x16 + (0)))))) + 8 ≤ 12)) <|
  last (x1 + (x7 + (x13 + (x14 + (x15 + (x16 + (0))))))) 3 (walk18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16)

def walk16 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : ℕ) : Bool :=
  guardStep (decide (x0 + (x1 + (x4 + (x7 + (x10 + (x15 + (0)))))) + 8 ≤ 13)) <|
  advance (x1 + (x7 + (x13 + (x14 + (x15 + (0)))))) (x5 + (x11 + (0))) 3 (walk17 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15)

def walk15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : ℕ) : Bool :=
  guardStep (decide (x0 + (x1 + (x3 + (x7 + (x9 + (x14 + (0)))))) + 8 ≤ 12)) <|
  advance (x1 + (x7 + (x13 + (x14 + (0))))) (x4 + (x10 + (0))) 3 (walk16 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)

def walk14 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : ℕ) : Bool :=
  guardStep (decide (x0 + (x1 + (x2 + (x7 + (x8 + (x13 + (0)))))) + 8 ≤ 10)) <|
  advance (x1 + (x7 + (x13 + (0)))) (x3 + (x9 + (0))) 2 (walk15 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13)

def walk13 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : ℕ) : Bool :=
  guardStep (lexLeNatList [x0,x1,x2,x3,x4,x5,x6] [x7,x8,x9,x10,x11,x12,x0] &&
    lexLeNatList [x0,x1] [x6,x12] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] [x0,x12,x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1] &&
    lexLeNatList [x0,x1] [x7,x1]) <|
  advance (x1 + (x7 + (0))) (x2 + (x8 + (0))) 1 (walk14 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12)

def walk12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℕ) : Bool :=
  last (x0 + (x7 + (x8 + (x9 + (x10 + (x11 + (0))))))) 2 (walk13 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11)

def walk11 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℕ) : Bool :=
  advance (x0 + (x7 + (x8 + (x9 + (x10 + (0)))))) (x5 + (0)) 3 (walk12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)

def walk10 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ) : Bool :=
  advance (x0 + (x7 + (x8 + (x9 + (0))))) (x4 + (0)) 3 (walk11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9)

def walk9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℕ) : Bool :=
  advance (x0 + (x7 + (x8 + (0)))) (x3 + (0)) 3 (walk10 x0 x1 x2 x3 x4 x5 x6 x7 x8)

def walk8 (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ) : Bool :=
  advance (x0 + (x7 + (0))) (x2 + (0)) 2 (walk9 x0 x1 x2 x3 x4 x5 x6 x7)

def walk7 (x0 x1 x2 x3 x4 x5 x6 : ℕ) : Bool :=
  guardStep (lexLeNatList [x0] [x6] &&
    lexLeNatList [x0,x1,x2,x3,x4,x5,x6] [x6,x5,x4,x3,x2,x1,x0]) <|
  advance (x0 + (0)) (x1 + (0)) 1 (walk8 x0 x1 x2 x3 x4 x5 x6)
end LeapsInBounds.Proofs.OneLow112.Prefix
