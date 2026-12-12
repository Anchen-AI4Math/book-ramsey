module

public import LeapsInBounds.Proofs.SevenLowAttachmentMoments
public import LeapsInBounds.Proofs.SevenLowArchiveCoverage

@[expose] public section

/-!
# A complete residual-certificate table, including multiplicities

The table is untrusted generated data. For each of the 3 × 35 × 35 ordered
triple choices an entry below 128 is the bitmask of a negative predicted
multiplicity; an entry at least 128 indexes one of the seventy existing
witnesses. Ordered pairs, including repetitions, are covered directly.
The verifier checks the signed count equations themselves, not just the
number of rows or the set of labels.
-/

namespace LeapsInBounds.Proofs.SevenLowResidualCover

open LeapsInBounds.Proofs.SevenLowAttachmentMoments
open LeapsInBounds.Proofs.SevenLowAttachments
open LeapsInBounds.Proofs.SevenLowArchiveCoverage
open LeapsInBounds.Proofs.SevenLowCodes

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def listLabel (g : Group) : Label :=
  Finset.univ.filter (fun i : Fin 7 => g.contains i.val)

def labelOfBits (n : Nat) : Label :=
  Finset.univ.filter (fun i : Fin 7 => n.testBit i.val)

def tripleAt (i : Fin 35) : Label := listLabel (triples.getD i.val [])

def target (g : Fin 3) (s : Label) : ℤ :=
  (if s.card = 1 then 8 else 2) -
    (((Finset.univ : Finset (Fin 7)).filter
      (fun j => ∀ i ∈ s, archiveAdj g.val i.val j.val = true)).card : ℤ)

def pushLabel (p : List Nat) (s : Label) : Label :=
  Finset.univ.filter (fun j : Fin 7 => ∃ i ∈ s, entry p i.val = j.val)

def cellLabelAt (k : Nat) (z : Fin 18) : Label :=
  listLabel ((SevenLowAttachments.cellGroups.getD k []).getD z.val [])

def cellLabelCount (k : Nat) (s : Label) : ℤ :=
  fiberCount (Finset.univ : Finset (Fin 18)) (cellLabelAt k) s

/-- Each label of size three occurs in the triple list. -/
theorem tripleAt_complete : ∀ s : Label, s.card = 3 → ∃ i : Fin 35, tripleAt i = s := by
  decide

def outcomeTable : List (List (List Nat)) :=
[[[3,3,3,3,3,5,5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6],
 [3,3,3,3,3,9,10,10,10,9,9,9,10,10,10,6,6,6,6,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
 [3,3,3,3,3,12,17,128,32,17,129,32,17,17,65,6,6,6,6,10,10,10,130,32,96,12,12,12,131,32,96,132,32,96,80],
 [3,3,3,3,3,12,133,16,16,134,16,16,33,65,16,6,6,6,6,10,10,10,34,80,16,12,12,12,135,80,16,136,80,16,80],
 [3,3,3,3,3,12,32,16,16,32,16,16,65,32,16,6,6,6,6,10,10,10,65,32,16,12,12,12,65,32,16,65,32,16,65],
 [5,9,12,12,12,5,5,5,5,9,9,9,12,12,12,6,6,6,6,10,10,10,12,12,12,12,12,12,12,12,12,12,12,12,12],
 [5,10,17,133,32,5,5,5,5,17,137,32,17,17,65,6,6,6,6,10,10,10,138,32,96,12,12,12,20,20,96,139,32,96,80],
 [5,10,128,16,16,5,5,5,5,140,16,16,33,65,16,6,6,6,6,10,10,10,141,80,16,12,12,12,142,80,16,143,80,16,80],
 [5,10,32,16,16,5,5,5,5,32,16,16,65,32,16,6,6,6,6,10,10,10,65,32,16,12,12,12,65,32,16,65,32,16,65],
 [6,9,17,134,32,9,17,140,32,9,9,9,17,17,65,6,6,6,6,10,10,10,144,32,96,12,12,12,145,32,96,24,24,96,80],
 [6,9,129,16,16,9,137,16,16,9,9,9,33,65,16,6,6,6,6,10,10,10,146,80,16,12,12,12,147,80,16,40,80,16,80],
 [6,9,32,16,16,9,32,16,16,9,9,9,65,32,16,6,6,6,6,10,10,10,65,32,16,12,12,12,65,32,16,65,32,16,65],
 [6,10,17,33,65,12,17,33,65,17,33,65,17,17,33,6,6,6,6,10,10,10,48,80,96,12,12,12,48,80,96,48,80,96,48],
 [6,10,17,65,32,12,17,65,32,17,65,32,17,17,65,6,6,6,6,10,10,10,65,32,65,12,12,12,65,32,65,65,32,65,65],
 [6,10,65,16,16,12,65,16,16,65,16,16,33,65,16,6,6,6,6,10,10,10,65,65,16,12,12,12,65,65,16,65,65,16,65],
 [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6],
 [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6],
 [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6],
 [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6],
 [6,10,10,10,10,10,10,10,10,10,10,10,10,10,10,6,6,6,6,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
 [6,10,10,10,10,10,10,10,10,10,10,10,10,10,10,6,6,6,6,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
 [6,10,10,10,10,10,10,10,10,10,10,10,10,10,10,6,6,6,6,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
 [6,10,130,34,65,12,138,141,65,144,146,65,48,65,65,6,6,6,6,10,10,10,34,80,34,12,12,12,48,80,96,48,80,96,48],
 [6,10,32,80,32,12,32,80,32,32,80,32,80,32,65,6,6,6,6,10,10,10,80,32,66,12,12,12,80,32,80,80,32,80,80],
 [6,10,96,16,16,12,96,16,16,96,16,16,96,65,16,6,6,6,6,10,10,10,34,66,16,12,12,12,96,80,16,96,80,16,80],
 [6,10,12,12,12,12,12,12,12,12,12,12,12,12,12,6,6,6,6,10,10,10,12,12,12,12,12,12,12,12,12,12,12,12,12],
 [6,10,12,12,12,12,12,12,12,12,12,12,12,12,12,6,6,6,6,10,10,10,12,12,12,12,12,12,12,12,12,12,12,12,12],
 [6,10,12,12,12,12,12,12,12,12,12,12,12,12,12,6,6,6,6,10,10,10,12,12,12,12,12,12,12,12,12,12,12,12,12],
 [6,10,131,135,65,12,20,142,65,145,147,65,48,65,65,6,6,6,6,10,10,10,48,80,96,12,12,12,20,20,96,48,80,96,48],
 [6,10,32,80,32,12,20,80,32,32,80,32,80,32,65,6,6,6,6,10,10,10,80,32,80,12,12,12,20,20,68,80,32,80,80],
 [6,10,96,16,16,12,96,16,16,96,16,16,96,65,16,6,6,6,6,10,10,10,96,80,16,12,12,12,96,68,16,96,80,16,80],
 [6,10,132,136,65,12,139,143,65,24,40,65,48,65,65,6,6,6,6,10,10,10,48,80,96,12,12,12,48,80,96,24,24,40,48],
 [6,10,32,80,32,12,32,80,32,24,80,32,80,32,65,6,6,6,6,10,10,10,80,32,80,12,12,12,80,32,80,24,24,80,80],
 [6,10,96,16,16,12,96,16,16,96,16,16,96,65,16,6,6,6,6,10,10,10,96,80,16,12,12,12,96,80,16,40,80,16,80],
 [6,10,80,80,65,12,80,80,65,80,80,65,48,65,65,6,6,6,6,10,10,10,48,80,80,12,12,12,48,80,80,48,80,80,48]],
 [[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],
 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],
 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],
 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],
 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],
 [3,3,3,3,3,5,5,5,5,9,9,9,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12],
 [3,3,3,3,3,5,5,5,5,17,148,32,17,17,96,12,20,149,32,32,150,32,151,32,96,12,12,12,20,20,96,152,32,96,80],
 [3,3,3,3,3,5,5,5,5,153,16,16,33,80,16,12,154,16,16,155,16,16,156,80,16,12,12,12,36,80,16,157,80,16,80],
 [3,3,3,3,3,5,5,5,5,32,16,16,158,32,16,12,32,16,16,32,16,16,159,32,16,12,12,12,160,32,16,161,32,16,80],
 [3,3,3,3,3,9,17,153,32,9,9,9,17,17,96,12,32,162,32,24,163,32,164,32,96,12,12,12,165,32,96,24,24,96,80],
 [3,3,3,3,3,9,148,16,16,9,9,9,33,80,16,12,166,16,16,167,16,16,168,80,16,12,12,12,169,80,16,40,80,16,80],
 [3,3,3,3,3,9,32,16,16,9,9,9,170,32,16,12,32,16,16,32,16,16,171,32,16,12,12,12,172,32,16,173,32,16,80],
 [3,3,3,3,3,12,17,33,158,17,33,170,17,17,33,12,174,175,176,177,178,179,180,80,96,12,12,12,181,80,96,182,80,96,80],
 [3,3,3,3,3,12,17,80,32,17,80,32,17,17,65,12,32,80,32,32,80,32,80,32,80,12,12,12,80,32,80,80,32,80,80],
 [3,3,3,3,3,12,96,16,16,96,16,16,33,65,16,12,96,16,16,96,16,16,96,80,16,12,12,12,96,80,16,96,80,16,80],
 [3,3,3,3,3,12,12,12,12,12,12,12,12,12,12,6,6,6,6,10,10,10,12,12,12,12,12,12,12,12,12,12,12,12,12],
 [3,3,3,3,3,12,20,154,32,32,166,32,174,32,96,6,6,6,6,18,183,32,18,18,96,12,12,12,20,20,96,184,32,96,80],
 [3,3,3,3,3,12,149,16,16,162,16,16,175,80,16,6,6,6,6,185,16,16,34,80,16,12,12,12,36,80,16,186,80,16,80],
 [3,3,3,3,3,12,32,16,16,32,16,16,176,32,16,6,6,6,6,32,16,16,187,32,16,12,12,12,188,32,16,189,32,16,80],
 [3,3,3,3,3,12,32,155,32,24,167,32,177,32,96,10,18,185,32,10,10,10,18,18,96,12,12,12,190,32,96,24,24,96,80],
 [3,3,3,3,3,12,150,16,16,163,16,16,178,80,16,10,183,16,16,10,10,10,34,80,16,12,12,12,191,80,16,40,80,16,80],
 [3,3,3,3,3,12,32,16,16,32,16,16,179,32,16,10,32,16,16,10,10,10,192,32,16,12,12,12,193,32,16,194,32,16,80],
 [3,3,3,3,3,12,151,156,159,164,168,171,180,80,96,12,18,34,187,18,34,192,18,18,34,12,12,12,195,80,96,196,80,96,80],
 [3,3,3,3,3,12,32,80,32,32,80,32,80,32,80,12,18,80,32,18,80,32,18,18,66,12,12,12,80,32,80,80,32,80,80],
 [3,3,3,3,3,12,96,16,16,96,16,16,96,80,16,12,96,16,16,96,16,16,34,66,16,12,12,12,96,80,16,96,80,16,80],
 [3,3,3,3,3,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12],
 [3,3,3,3,3,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12],
 [3,3,3,3,3,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12],
 [3,3,3,3,3,12,20,36,160,165,169,172,181,80,96,12,20,36,188,190,191,193,195,80,96,12,12,12,20,20,36,197,80,96,80],
 [3,3,3,3,3,12,20,80,32,32,80,32,80,32,80,12,20,80,32,32,80,32,80,32,80,12,12,12,20,20,68,80,32,80,80],
 [3,3,3,3,3,12,96,16,16,96,16,16,96,80,16,12,96,16,16,96,16,16,96,80,16,12,12,12,36,68,16,96,80,16,80],
 [3,3,3,3,3,12,152,157,161,24,40,173,182,80,96,12,184,186,189,24,40,194,196,80,96,12,12,12,197,80,96,24,24,40,80],
 [3,3,3,3,3,12,32,80,32,24,80,32,80,32,80,12,32,80,32,24,80,32,80,32,80,12,12,12,80,32,80,24,24,72,80],
 [3,3,3,3,3,12,96,16,16,96,16,16,96,80,16,12,96,16,16,96,16,16,96,80,16,12,12,12,96,80,16,40,72,16,80],
 [3,3,3,3,3,12,80,80,80,80,80,80,80,80,80,12,80,80,80,80,80,80,80,80,80,12,12,12,80,80,80,80,80,80,80]],
 [[3,3,3,3,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],
 [3,3,3,3,3,5,5,5,5,9,9,9,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
 [3,3,3,3,3,5,5,5,5,18,18,18,18,18,18,10,18,18,18,10,10,10,18,18,18,18,18,18,18,18,18,18,18,18,18],
 [3,3,3,3,3,5,5,5,5,24,16,16,33,33,16,10,18,16,16,10,10,10,18,18,16,24,16,16,33,33,16,24,24,16,33],
 [3,3,3,3,3,5,5,5,5,24,16,16,33,32,16,10,18,16,16,10,10,10,18,18,16,24,16,16,36,32,16,24,24,16,80],
 [5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],
 [5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],
 [5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],
 [5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],
 [5,9,18,24,24,5,5,5,5,9,9,9,24,24,24,10,18,24,24,10,10,10,18,18,24,24,24,24,24,24,24,24,24,24,24],
 [5,9,18,16,16,5,5,5,5,9,9,9,33,33,16,10,18,16,16,10,10,10,18,18,16,24,16,16,33,33,16,24,24,16,33],
 [5,9,18,16,16,5,5,5,5,9,9,9,33,32,16,10,18,16,16,10,10,10,18,18,16,24,16,16,36,32,16,24,24,16,80],
 [5,10,18,33,33,5,5,5,5,24,33,33,33,33,33,10,18,33,33,10,10,10,18,18,33,24,33,33,33,33,33,24,24,33,33],
 [5,10,18,33,32,5,5,5,5,24,33,32,33,32,33,10,18,36,32,10,10,10,18,18,80,24,36,32,36,32,36,24,24,80,80],
 [5,10,18,16,16,5,5,5,5,24,16,16,33,33,16,10,18,16,16,10,10,10,18,18,16,24,16,16,33,33,16,24,24,16,33],
 [5,10,10,10,10,5,5,5,5,10,10,10,10,10,10,6,6,6,6,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
 [5,10,18,18,18,5,5,5,5,18,18,18,18,18,18,6,6,6,6,10,10,10,18,18,18,18,18,18,18,18,18,18,18,18,18],
 [5,10,18,16,16,5,5,5,5,24,16,16,33,36,16,6,6,6,6,10,10,10,18,18,16,24,16,16,36,36,16,24,24,16,36],
 [5,10,18,16,16,5,5,5,5,24,16,16,33,32,16,6,6,6,6,10,10,10,18,18,16,24,16,16,36,32,16,24,24,16,80],
 [5,10,10,10,10,5,5,5,5,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
 [5,10,10,10,10,5,5,5,5,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
 [5,10,10,10,10,5,5,5,5,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
 [5,10,18,18,18,5,5,5,5,18,18,18,18,18,18,10,18,18,18,10,10,10,18,18,18,18,18,18,18,18,18,18,18,18,18],
 [5,10,18,18,18,5,5,5,5,18,18,18,18,18,18,10,18,18,18,10,10,10,18,18,18,18,18,18,18,18,18,18,18,18,18],
 [5,10,18,16,16,5,5,5,5,24,16,16,33,80,16,10,18,16,16,10,10,10,18,18,16,24,16,16,36,80,16,24,24,16,80],
 [5,10,18,24,24,5,5,5,5,24,24,24,24,24,24,10,18,24,24,10,10,10,18,18,24,12,12,12,24,24,24,24,24,24,24],
 [5,10,18,16,16,5,5,5,5,24,16,16,33,36,16,10,18,16,16,10,10,10,18,18,16,12,12,12,36,36,16,24,24,16,36],
 [5,10,18,16,16,5,5,5,5,24,16,16,33,32,16,10,18,16,16,10,10,10,18,18,16,12,12,12,36,32,16,24,24,16,80],
 [5,10,18,33,36,5,5,5,5,24,33,36,33,36,33,10,18,36,36,10,10,10,18,18,36,24,36,36,36,36,36,24,24,36,36],
 [5,10,18,33,32,5,5,5,5,24,33,32,33,32,33,10,18,36,32,10,10,10,18,18,80,24,36,32,36,32,36,24,24,80,80],
 [5,10,18,16,16,5,5,5,5,24,16,16,33,36,16,10,18,16,16,10,10,10,18,18,16,24,16,16,36,36,16,24,24,16,36],
 [5,10,18,24,24,5,5,5,5,24,24,24,24,24,24,10,18,24,24,10,10,10,18,18,24,24,24,24,24,24,24,24,24,24,24],
 [5,10,18,24,24,5,5,5,5,24,24,24,24,24,24,10,18,24,24,10,10,10,18,18,24,24,24,24,24,24,24,24,24,24,24],
 [5,10,18,16,16,5,5,5,5,24,16,16,33,80,16,10,18,16,16,10,10,10,18,18,16,24,16,16,36,80,16,24,24,16,80],
 [5,10,18,33,80,5,5,5,5,24,33,80,33,80,33,10,18,36,80,10,10,10,18,18,80,24,36,80,36,80,36,24,24,80,80]]]

def outcome (g : Fin 3) (a b : Fin 35) : Nat :=
  ((outcomeTable.getD g.val []).getD a.val []).getD b.val 0

/-- Check either a negative multiplicity or an exact transport to a cell. -/
def outcomeValid (g : Fin 3) (a b : Fin 35) : Prop :=
  let n := outcome g a b
  if n < 128 then prediction (target g) (tripleAt a) (tripleAt b) (labelOfBits n) < 0
  else
    ∃ w : Wit, witnesses[n - 128]? = some w ∧
      w.graph = g.val ∧ w.cell < 19 ∧ w.perm ∈ perms48 ∧
      (∀ i j : Fin 7, archiveAdj g.val i.val j.val =
        cellAdj w.cell (entry w.perm i.val) (entry w.perm j.val)) ∧
      ∀ s : Label, prediction (target g) (tripleAt a) (tripleAt b) s =
        cellLabelCount w.cell (pushLabel w.perm s)

/-- The computable form avoids a search over the infinite type Wit. -/
def checkOutcome (g : Fin 3) (a b : Fin 35) : Bool :=
  let n := outcome g a b
  if n < 128 then decide (prediction (target g) (tripleAt a) (tripleAt b) (labelOfBits n) < 0)
  else match witnesses[n - 128]? with
    | none => false
    | some w => decide (w.graph = g.val ∧ w.cell < 19 ∧ w.perm ∈ perms48 ∧
        (∀ i j : Fin 7, archiveAdj g.val i.val j.val =
          cellAdj w.cell (entry w.perm i.val) (entry w.perm j.val)) ∧
        ∀ s : Label, prediction (target g) (tripleAt a) (tripleAt b) s =
          cellLabelCount w.cell (pushLabel w.perm s))

theorem checkOutcome_sound (g : Fin 3) (a b : Fin 35)
    (h : checkOutcome g a b = true) : outcomeValid g a b := by
  unfold checkOutcome at h
  unfold outcomeValid
  by_cases hn : outcome g a b < 128
  · simp only [if_pos hn] at h ⊢
    exact of_decide_eq_true h
  · simp only [if_neg hn] at h ⊢
    cases hw : witnesses[outcome g a b - 128]? with
    | none => simp [hw] at h
    | some w =>
      simp only [hw] at h
      exact ⟨w, rfl, of_decide_eq_true h⟩

/- Each row is checked in a separate declaration to limit kernel peak RSS.
   These are independent computations; no compiler-evaluation axioms. -/
theorem row_0_0 : ∀ b : Fin 35, checkOutcome 0 0 b = true := by decide
theorem row_0_1 : ∀ b : Fin 35, checkOutcome 0 1 b = true := by decide
theorem row_0_2 : ∀ b : Fin 35, checkOutcome 0 2 b = true := by decide
theorem row_0_3 : ∀ b : Fin 35, checkOutcome 0 3 b = true := by decide
theorem row_0_4 : ∀ b : Fin 35, checkOutcome 0 4 b = true := by decide
theorem row_0_5 : ∀ b : Fin 35, checkOutcome 0 5 b = true := by decide
theorem row_0_6 : ∀ b : Fin 35, checkOutcome 0 6 b = true := by decide
theorem row_0_7 : ∀ b : Fin 35, checkOutcome 0 7 b = true := by decide
theorem row_0_8 : ∀ b : Fin 35, checkOutcome 0 8 b = true := by decide
theorem row_0_9 : ∀ b : Fin 35, checkOutcome 0 9 b = true := by decide
theorem row_0_10 : ∀ b : Fin 35, checkOutcome 0 10 b = true := by decide
theorem row_0_11 : ∀ b : Fin 35, checkOutcome 0 11 b = true := by decide
theorem row_0_12 : ∀ b : Fin 35, checkOutcome 0 12 b = true := by decide
theorem row_0_13 : ∀ b : Fin 35, checkOutcome 0 13 b = true := by decide
theorem row_0_14 : ∀ b : Fin 35, checkOutcome 0 14 b = true := by decide
theorem row_0_15 : ∀ b : Fin 35, checkOutcome 0 15 b = true := by decide
theorem row_0_16 : ∀ b : Fin 35, checkOutcome 0 16 b = true := by decide
theorem row_0_17 : ∀ b : Fin 35, checkOutcome 0 17 b = true := by decide
theorem row_0_18 : ∀ b : Fin 35, checkOutcome 0 18 b = true := by decide
theorem row_0_19 : ∀ b : Fin 35, checkOutcome 0 19 b = true := by decide
theorem row_0_20 : ∀ b : Fin 35, checkOutcome 0 20 b = true := by decide
theorem row_0_21 : ∀ b : Fin 35, checkOutcome 0 21 b = true := by decide
theorem row_0_22 : ∀ b : Fin 35, checkOutcome 0 22 b = true := by decide
theorem row_0_23 : ∀ b : Fin 35, checkOutcome 0 23 b = true := by decide
theorem row_0_24 : ∀ b : Fin 35, checkOutcome 0 24 b = true := by decide
theorem row_0_25 : ∀ b : Fin 35, checkOutcome 0 25 b = true := by decide
theorem row_0_26 : ∀ b : Fin 35, checkOutcome 0 26 b = true := by decide
theorem row_0_27 : ∀ b : Fin 35, checkOutcome 0 27 b = true := by decide
theorem row_0_28 : ∀ b : Fin 35, checkOutcome 0 28 b = true := by decide
theorem row_0_29 : ∀ b : Fin 35, checkOutcome 0 29 b = true := by decide
theorem row_0_30 : ∀ b : Fin 35, checkOutcome 0 30 b = true := by decide
theorem row_0_31 : ∀ b : Fin 35, checkOutcome 0 31 b = true := by decide
theorem row_0_32 : ∀ b : Fin 35, checkOutcome 0 32 b = true := by decide
theorem row_0_33 : ∀ b : Fin 35, checkOutcome 0 33 b = true := by decide
theorem row_0_34 : ∀ b : Fin 35, checkOutcome 0 34 b = true := by decide
theorem row_1_0 : ∀ b : Fin 35, checkOutcome 1 0 b = true := by decide
theorem row_1_1 : ∀ b : Fin 35, checkOutcome 1 1 b = true := by decide
theorem row_1_2 : ∀ b : Fin 35, checkOutcome 1 2 b = true := by decide
theorem row_1_3 : ∀ b : Fin 35, checkOutcome 1 3 b = true := by decide
theorem row_1_4 : ∀ b : Fin 35, checkOutcome 1 4 b = true := by decide
theorem row_1_5 : ∀ b : Fin 35, checkOutcome 1 5 b = true := by decide
theorem row_1_6 : ∀ b : Fin 35, checkOutcome 1 6 b = true := by decide
theorem row_1_7 : ∀ b : Fin 35, checkOutcome 1 7 b = true := by decide
theorem row_1_8 : ∀ b : Fin 35, checkOutcome 1 8 b = true := by decide
theorem row_1_9 : ∀ b : Fin 35, checkOutcome 1 9 b = true := by decide
theorem row_1_10 : ∀ b : Fin 35, checkOutcome 1 10 b = true := by decide
theorem row_1_11 : ∀ b : Fin 35, checkOutcome 1 11 b = true := by decide
theorem row_1_12 : ∀ b : Fin 35, checkOutcome 1 12 b = true := by decide
theorem row_1_13 : ∀ b : Fin 35, checkOutcome 1 13 b = true := by decide
theorem row_1_14 : ∀ b : Fin 35, checkOutcome 1 14 b = true := by decide
theorem row_1_15 : ∀ b : Fin 35, checkOutcome 1 15 b = true := by decide
theorem row_1_16 : ∀ b : Fin 35, checkOutcome 1 16 b = true := by decide
theorem row_1_17 : ∀ b : Fin 35, checkOutcome 1 17 b = true := by decide
theorem row_1_18 : ∀ b : Fin 35, checkOutcome 1 18 b = true := by decide
theorem row_1_19 : ∀ b : Fin 35, checkOutcome 1 19 b = true := by decide
theorem row_1_20 : ∀ b : Fin 35, checkOutcome 1 20 b = true := by decide
theorem row_1_21 : ∀ b : Fin 35, checkOutcome 1 21 b = true := by decide
theorem row_1_22 : ∀ b : Fin 35, checkOutcome 1 22 b = true := by decide
theorem row_1_23 : ∀ b : Fin 35, checkOutcome 1 23 b = true := by decide
theorem row_1_24 : ∀ b : Fin 35, checkOutcome 1 24 b = true := by decide
theorem row_1_25 : ∀ b : Fin 35, checkOutcome 1 25 b = true := by decide
theorem row_1_26 : ∀ b : Fin 35, checkOutcome 1 26 b = true := by decide
theorem row_1_27 : ∀ b : Fin 35, checkOutcome 1 27 b = true := by decide
theorem row_1_28 : ∀ b : Fin 35, checkOutcome 1 28 b = true := by decide
theorem row_1_29 : ∀ b : Fin 35, checkOutcome 1 29 b = true := by decide
theorem row_1_30 : ∀ b : Fin 35, checkOutcome 1 30 b = true := by decide
theorem row_1_31 : ∀ b : Fin 35, checkOutcome 1 31 b = true := by decide
theorem row_1_32 : ∀ b : Fin 35, checkOutcome 1 32 b = true := by decide
theorem row_1_33 : ∀ b : Fin 35, checkOutcome 1 33 b = true := by decide
theorem row_1_34 : ∀ b : Fin 35, checkOutcome 1 34 b = true := by decide
theorem row_2_0 : ∀ b : Fin 35, checkOutcome 2 0 b = true := by decide
theorem row_2_1 : ∀ b : Fin 35, checkOutcome 2 1 b = true := by decide
theorem row_2_2 : ∀ b : Fin 35, checkOutcome 2 2 b = true := by decide
theorem row_2_3 : ∀ b : Fin 35, checkOutcome 2 3 b = true := by decide
theorem row_2_4 : ∀ b : Fin 35, checkOutcome 2 4 b = true := by decide
theorem row_2_5 : ∀ b : Fin 35, checkOutcome 2 5 b = true := by decide
theorem row_2_6 : ∀ b : Fin 35, checkOutcome 2 6 b = true := by decide
theorem row_2_7 : ∀ b : Fin 35, checkOutcome 2 7 b = true := by decide
theorem row_2_8 : ∀ b : Fin 35, checkOutcome 2 8 b = true := by decide
theorem row_2_9 : ∀ b : Fin 35, checkOutcome 2 9 b = true := by decide
theorem row_2_10 : ∀ b : Fin 35, checkOutcome 2 10 b = true := by decide
theorem row_2_11 : ∀ b : Fin 35, checkOutcome 2 11 b = true := by decide
theorem row_2_12 : ∀ b : Fin 35, checkOutcome 2 12 b = true := by decide
theorem row_2_13 : ∀ b : Fin 35, checkOutcome 2 13 b = true := by decide
theorem row_2_14 : ∀ b : Fin 35, checkOutcome 2 14 b = true := by decide
theorem row_2_15 : ∀ b : Fin 35, checkOutcome 2 15 b = true := by decide
theorem row_2_16 : ∀ b : Fin 35, checkOutcome 2 16 b = true := by decide
theorem row_2_17 : ∀ b : Fin 35, checkOutcome 2 17 b = true := by decide
theorem row_2_18 : ∀ b : Fin 35, checkOutcome 2 18 b = true := by decide
theorem row_2_19 : ∀ b : Fin 35, checkOutcome 2 19 b = true := by decide
theorem row_2_20 : ∀ b : Fin 35, checkOutcome 2 20 b = true := by decide
theorem row_2_21 : ∀ b : Fin 35, checkOutcome 2 21 b = true := by decide
theorem row_2_22 : ∀ b : Fin 35, checkOutcome 2 22 b = true := by decide
theorem row_2_23 : ∀ b : Fin 35, checkOutcome 2 23 b = true := by decide
theorem row_2_24 : ∀ b : Fin 35, checkOutcome 2 24 b = true := by decide
theorem row_2_25 : ∀ b : Fin 35, checkOutcome 2 25 b = true := by decide
theorem row_2_26 : ∀ b : Fin 35, checkOutcome 2 26 b = true := by decide
theorem row_2_27 : ∀ b : Fin 35, checkOutcome 2 27 b = true := by decide
theorem row_2_28 : ∀ b : Fin 35, checkOutcome 2 28 b = true := by decide
theorem row_2_29 : ∀ b : Fin 35, checkOutcome 2 29 b = true := by decide
theorem row_2_30 : ∀ b : Fin 35, checkOutcome 2 30 b = true := by decide
theorem row_2_31 : ∀ b : Fin 35, checkOutcome 2 31 b = true := by decide
theorem row_2_32 : ∀ b : Fin 35, checkOutcome 2 32 b = true := by decide
theorem row_2_33 : ∀ b : Fin 35, checkOutcome 2 33 b = true := by decide
theorem row_2_34 : ∀ b : Fin 35, checkOutcome 2 34 b = true := by decide

theorem all_outcomes (g : Fin 3) (a b : Fin 35) : checkOutcome g a b = true := by
  fin_cases g
  · fin_cases a
    · exact row_0_0 b
    · exact row_0_1 b
    · exact row_0_2 b
    · exact row_0_3 b
    · exact row_0_4 b
    · exact row_0_5 b
    · exact row_0_6 b
    · exact row_0_7 b
    · exact row_0_8 b
    · exact row_0_9 b
    · exact row_0_10 b
    · exact row_0_11 b
    · exact row_0_12 b
    · exact row_0_13 b
    · exact row_0_14 b
    · exact row_0_15 b
    · exact row_0_16 b
    · exact row_0_17 b
    · exact row_0_18 b
    · exact row_0_19 b
    · exact row_0_20 b
    · exact row_0_21 b
    · exact row_0_22 b
    · exact row_0_23 b
    · exact row_0_24 b
    · exact row_0_25 b
    · exact row_0_26 b
    · exact row_0_27 b
    · exact row_0_28 b
    · exact row_0_29 b
    · exact row_0_30 b
    · exact row_0_31 b
    · exact row_0_32 b
    · exact row_0_33 b
    · exact row_0_34 b
  · fin_cases a
    · exact row_1_0 b
    · exact row_1_1 b
    · exact row_1_2 b
    · exact row_1_3 b
    · exact row_1_4 b
    · exact row_1_5 b
    · exact row_1_6 b
    · exact row_1_7 b
    · exact row_1_8 b
    · exact row_1_9 b
    · exact row_1_10 b
    · exact row_1_11 b
    · exact row_1_12 b
    · exact row_1_13 b
    · exact row_1_14 b
    · exact row_1_15 b
    · exact row_1_16 b
    · exact row_1_17 b
    · exact row_1_18 b
    · exact row_1_19 b
    · exact row_1_20 b
    · exact row_1_21 b
    · exact row_1_22 b
    · exact row_1_23 b
    · exact row_1_24 b
    · exact row_1_25 b
    · exact row_1_26 b
    · exact row_1_27 b
    · exact row_1_28 b
    · exact row_1_29 b
    · exact row_1_30 b
    · exact row_1_31 b
    · exact row_1_32 b
    · exact row_1_33 b
    · exact row_1_34 b
  · fin_cases a
    · exact row_2_0 b
    · exact row_2_1 b
    · exact row_2_2 b
    · exact row_2_3 b
    · exact row_2_4 b
    · exact row_2_5 b
    · exact row_2_6 b
    · exact row_2_7 b
    · exact row_2_8 b
    · exact row_2_9 b
    · exact row_2_10 b
    · exact row_2_11 b
    · exact row_2_12 b
    · exact row_2_13 b
    · exact row_2_14 b
    · exact row_2_15 b
    · exact row_2_16 b
    · exact row_2_17 b
    · exact row_2_18 b
    · exact row_2_19 b
    · exact row_2_20 b
    · exact row_2_21 b
    · exact row_2_22 b
    · exact row_2_23 b
    · exact row_2_24 b
    · exact row_2_25 b
    · exact row_2_26 b
    · exact row_2_27 b
    · exact row_2_28 b
    · exact row_2_29 b
    · exact row_2_30 b
    · exact row_2_31 b
    · exact row_2_32 b
    · exact row_2_33 b
    · exact row_2_34 b

/-- If all predicted counts are nonnegative, there is an actual archive cell
with the precise adjacency and label multiplicities. -/
theorem cover_of_nonnegative (g : Fin 3) (x y : Label)
    (hx : x.card = 3) (hy : y.card = 3)
    (h : ∀ s, 0 ≤ prediction (target g) x y s) :
    ∃ w : Wit, w.cell < 19 ∧ w.perm ∈ perms48 ∧
      (∀ i j : Fin 7, archiveAdj g.val i.val j.val =
        cellAdj w.cell (entry w.perm i.val) (entry w.perm j.val)) ∧
      ∀ s : Label, prediction (target g) x y s =
        cellLabelCount w.cell (pushLabel w.perm s) := by
  obtain ⟨a, rfl⟩ := tripleAt_complete x hx
  obtain ⟨b, rfl⟩ := tripleAt_complete y hy
  have hv := checkOutcome_sound g a b (all_outcomes g a b)
  unfold outcomeValid at hv
  by_cases hn : outcome g a b < 128
  · simp only [if_pos hn] at hv
    exact False.elim ((not_lt_of_ge (h (labelOfBits (outcome g a b)))) hv)
  · simp only [if_neg hn] at hv
    obtain ⟨w, -, -, hw⟩ := hv
    exact ⟨w, hw⟩

end LeapsInBounds.Proofs.SevenLowResidualCover
