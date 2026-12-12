module
public import LeapsInBounds.Proofs.BookRamseyDefectTrSupply
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Duel.Batch07_00
set_option maxHeartbeats 24000000
set_option maxRecDepth 4096
variable {r d : Mat} (s : Layout r 7) (h : Frame r d)
include h

private theorem c0 : s.block ≠ Model.red 8658234464 :=
  excludes s h good7 _ (.node 2 0 32318274979152704075181104044106279318632573424256919531375461934761471054980213087070197272363702028861410600188580700262322160725115598408706009138700429170053936198544633868978681186575496832723287993608304595064 [(.node 2 1 24100180308021183990463030140889105117347999447858910752550792811385641638644503533549485869113181855512110761654645988277270296284730961379377668328467962192213324933776237971171894762607901393289539382405485523048039559729272 [])]) (by decide +kernel)
def entries : List ℕ := [8658234464]
theorem solved (a) (ha : a ∈ entries) : s.block ≠ Model.red a := by
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl
  · exact c0 s h
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Duel.Batch07_00
