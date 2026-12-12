module

public import LeapsInBounds.Proofs.SevenLow.Case000Bits
public import LeapsInBounds.Proofs.SevenLow.Case001Bits
public import LeapsInBounds.Proofs.SevenLow.Case002Bits
public import LeapsInBounds.Proofs.SevenLow.Case003Bits
public import LeapsInBounds.Proofs.SevenLow.Case004Bits
public import LeapsInBounds.Proofs.SevenLow.Case005Bits
public import LeapsInBounds.Proofs.SevenLow.Case006Bits
public import LeapsInBounds.Proofs.SevenLow.Case007Bits
public import LeapsInBounds.Proofs.SevenLow.Case008Bits
public import LeapsInBounds.Proofs.SevenLow.Case009Bits
public import LeapsInBounds.Proofs.SevenLow.Case010Bits
public import LeapsInBounds.Proofs.SevenLow.Case011Bits
public import LeapsInBounds.Proofs.SevenLow.Case012Bits
public import LeapsInBounds.Proofs.SevenLow.Case013Bits
public import LeapsInBounds.Proofs.SevenLow.Case014Bits
public import LeapsInBounds.Proofs.SevenLow.Case015Bits
public import LeapsInBounds.Proofs.SevenLow.Case016Bits
public import LeapsInBounds.Proofs.SevenLow.Case017Bits
public import LeapsInBounds.Proofs.SevenLow.Case018Bits

@[expose] public section

namespace LeapsInBounds.Proofs.SevenLow.Cells

/-- All 19 formulas use the same masks and groups as the graph argument. -/
theorem cellCNF_unsat (k : Nat) (hk : k < 19) : (cellCNF k).Unsat := by
  interval_cases k
  · exact Case000Bits.unsat
  · exact Case001Bits.unsat
  · exact Case002Bits.unsat
  · exact Case003Bits.unsat
  · exact Case004Bits.unsat
  · exact Case005Bits.unsat
  · exact Case006Bits.unsat
  · exact Case007Bits.unsat
  · exact Case008Bits.unsat
  · exact Case009Bits.unsat
  · exact Case010Bits.unsat
  · exact Case011Bits.unsat
  · exact Case012Bits.unsat
  · exact Case013Bits.unsat
  · exact Case014Bits.unsat
  · exact Case015Bits.unsat
  · exact Case016Bits.unsat
  · exact Case017Bits.unsat
  · exact Case018Bits.unsat

#print axioms cellCNF_unsat
end LeapsInBounds.Proofs.SevenLow.Cells
