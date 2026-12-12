module
public import LeapsInBounds.Proofs.BookRamseyDefectTrSupply
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Duel.Batch16_10
set_option maxHeartbeats 24000000
set_option maxRecDepth 4096
variable {r d : Mat} (s : Layout r 16) (h : Frame r d)
include h

private theorem c0 : s.block ≠ Model.red 8591119440 :=
  excludes s h good16 _ (.node 0 2 83784554592585599596652285501234671369597509388433657836305414939951176378024301246118862156029601088234733364368666440745519458065419352978112755659871708404105634218713520193672337 [(.node 1 2 83671091276251376215742389585694617013928054077738515550401393724610603045322440860957960344998961143857228415738690802734933385456485517061858619831879843071824375045053046664992010 [])]) (by decide +kernel)
def entries : List ℕ := [8591119440]
theorem solved (a) (ha : a ∈ entries) : s.block ≠ Model.red a := by
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl
  · exact c0 s h
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Duel.Batch16_10
