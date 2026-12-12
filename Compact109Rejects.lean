module
public import LeapsInBounds.Proofs.SevenLow.Case004Bits
@[expose] public section


open LeapsInBounds.Proofs.SevenLow
open Cells LratBits
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

-- Delete the last inference from a real four-step refutation.
example : checkBits (cellCNFList 4) (actions 4 Case004Bits.codes.dropLast) = false := by
  decide +kernel

-- The first conflict references an absent input clause.
example : checkBits (cellCNFList 4) (actions 4 (16383 :: Case004Bits.codes.tail)) = false := by
  decide +kernel
