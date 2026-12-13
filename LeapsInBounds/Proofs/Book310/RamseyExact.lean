module
public import LeapsInBounds.Proofs.Book310.TwoDesigns
public import LeapsInBounds.Proofs.BookRamseyDefectTriangleClose
public import LeapsInBounds.Proofs.BookRamseyDefectPath
@[expose] public section


namespace BookRamsey
open LeapsInBounds.Proofs.BookRamseyDefectQuotient

/-- Neither three-low design can be realized in an avoiding graph. -/
theorem TwoDesigns.closed : TwoDesigns.Closed := by
  intro q hq
  simp only [TwoDesigns.remaining,twoRemaining,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · intro A a b hr
    exact PathPair.exclude hr
  · exact fun _ => Triad.exclude

theorem SevenDesigns.closed : SevenDesigns.Closed :=
  TwoDesigns.reduce.mpr TwoDesigns.closed

theorem upper_3_10_25 : LeapsInBounds.BookRamsey.UpperBound 3 10 25 :=
  SevenDesigns.upper_iff.mpr SevenDesigns.closed

theorem ramsey_3_10 : Ramsey 3 10 = 25 :=
  SevenDesigns.exact_iff.mpr SevenDesigns.closed

end BookRamsey
