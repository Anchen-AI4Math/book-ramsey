module
public import LeapsInBounds.Proofs.BookRamseyDefectContactCfg
public import LeapsInBounds.Proofs.WeightedEdgeCover
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Forced
set_option maxHeartbeats 50000000
set_option maxRecDepth 16384


open WeightedEdgeCover

def cert0 : CertTree :=
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 1 [(9,9,true,0,95,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.killDeg 14 9 23 false) .leaf

theorem cert0_ok : tested 101012 cert0 = true := by decide +kernel

def cert1 : CertTree :=
  CertTree.step (.pairStep 0 13 512 512 2 [(9,9,false,2,78,false)]) <|
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,70,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 1 13 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,54,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 2 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,54,false)]) <|
  CertTree.step (.pairStep 4 13 512 512 1 [(9,9,true,2,78,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,55,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,23,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,2,55,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,1,54,false)]) <|
  CertTree.step (.pairStep 6 13 512 512 1 [(9,9,true,1,109,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 7 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 8 13 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,41,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,23,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,23,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 13 14 512 512 2 [(9,9,false,1,74,false)]) <|
  CertTree.step (.pairStep 13 17 512 512 2 [(9,9,false,1,74,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 3 14 512 512 2 [(9,9,false,2,68,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 1 [(9,9,true,2,2,false)]) <|
  CertTree.step (.pairStep 12 14 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 10 12 512 512 1 [(9,9,true,0,13,false)]) <|
  CertTree.branch 9 13 (CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,2,19,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,0,76,false)]) <|
  CertTree.step (.killDeg 13 9 16 false) .leaf) (CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 7 9 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 9 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 10 13 512 512 1 [(9,9,true,2,8,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 7 10 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.branch 1 11 (CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,2,18,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.step (.pairStep 0 3 512 512 2 [(9,9,false,1,73,false)]) <|
  CertTree.step (.pairStep 3 9 512 512 2 [(9,9,false,2,73,false)]) <|
  CertTree.step (.pairStep 3 10 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 3 11 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 3 13 512 512 1 [(9,9,true,0,0,true)]) <|
  CertTree.step (.pairStep 4 10 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 4 11 512 512 1 [(9,9,true,1,77,false)]) <|
  CertTree.step (.pairStep 5 11 512 512 2 [(9,9,false,2,16,false)]) <|
  CertTree.step (.pairStep 5 13 512 512 1 [(9,9,true,1,76,false)]) <|
  CertTree.step (.killDeg 13 9 16 false) .leaf) (CertTree.step (.pairStep 1 7 512 512 2 [(9,9,false,1,73,false)]) <|
  CertTree.step (.pairStep 1 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 6 12 512 512 1 [(9,9,true,0,4,false)]) <|
  CertTree.step (.killDeg 6 9 18 false) .leaf))

theorem cert1_ok : tested 108566 cert1 = true := by decide +kernel

def cert2 : CertTree :=
  CertTree.step (.pairStep 0 14 512 512 1 [(9,9,true,0,48,false)]) <|
  CertTree.step (.pairStep 1 4 512 512 1 [(9,9,true,0,70,false)]) <|
  CertTree.step (.pairStep 1 6 512 512 1 [(9,9,true,0,38,false)]) <|
  CertTree.step (.pairStep 1 7 512 512 1 [(9,9,true,0,68,false)]) <|
  CertTree.step (.pairStep 1 14 512 512 1 [(9,9,true,0,50,false)]) <|
  CertTree.step (.pairStep 2 6 512 512 2 [(9,9,false,2,54,false)]) <|
  CertTree.step (.pairStep 2 11 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 2 14 512 512 2 [(9,9,false,2,54,false)]) <|
  CertTree.step (.pairStep 4 7 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 5 10 512 512 1 [(9,9,true,2,55,false)]) <|
  CertTree.step (.pairStep 5 14 512 512 1 [(9,9,true,2,23,false)]) <|
  CertTree.step (.pairStep 5 17 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 6 7 512 512 1 [(9,9,true,0,100,false)]) <|
  CertTree.step (.pairStep 6 8 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 6 9 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 6 10 512 512 1 [(9,9,true,1,58,false)]) <|
  CertTree.step (.pairStep 6 11 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 6 14 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.pairStep 7 8 512 512 1 [(9,9,true,1,90,false)]) <|
  CertTree.step (.pairStep 7 11 512 512 1 [(9,9,true,2,4,false)]) <|
  CertTree.step (.pairStep 7 14 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 8 11 512 512 1 [(9,9,true,0,73,false)]) <|
  CertTree.step (.pairStep 8 14 512 512 1 [(9,9,true,2,26,false)]) <|
  CertTree.step (.pairStep 9 10 512 512 1 [(9,9,true,0,41,false)]) <|
  CertTree.step (.pairStep 9 14 512 512 2 [(9,9,false,2,23,false)]) <|
  CertTree.step (.pairStep 10 11 512 512 1 [(9,9,true,0,9,false)]) <|
  CertTree.step (.pairStep 10 14 512 512 1 [(9,9,true,1,54,false)]) <|
  CertTree.step (.pairStep 10 17 512 512 1 [(9,9,true,1,23,false)]) <|
  CertTree.step (.pairStep 11 12 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 11 13 512 512 1 [(9,9,true,1,4,false)]) <|
  CertTree.step (.pairStep 11 14 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 12 13 512 512 1 [(9,9,true,0,12,false)]) <|
  CertTree.step (.pairStep 14 17 512 512 1 [(9,9,true,1,1,false)]) <|
  CertTree.step (.pairStep 0 6 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 0 10 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 1 10 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 2 10 512 512 2 [(9,9,false,2,22,false)]) <|
  CertTree.step (.pairStep 0 1 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 0 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 1 2 512 512 2 [(9,9,false,1,26,false)]) <|
  CertTree.step (.pairStep 1 8 512 512 1 [(9,9,true,1,26,false)]) <|
  CertTree.step (.pairStep 1 11 512 512 1 [(9,9,true,1,73,false)]) <|
  CertTree.step (.pairStep 2 8 512 512 1 [(9,9,true,1,122,false)]) <|
  CertTree.step (.pairStep 2 9 512 512 1 [(9,9,true,1,32,false)]) <|
  CertTree.step (.pairStep 9 11 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 0 2 512 512 1 [(9,9,true,2,32,false)]) <|
  CertTree.step (.pairStep 0 8 512 512 2 [(9,9,false,2,26,false)]) <|
  CertTree.step (.pairStep 0 11 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 0 12 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 0 13 512 512 1 [(9,9,true,1,8,false)]) <|
  CertTree.step (.pairStep 1 9 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 0 7 512 512 2 [(9,9,false,1,18,false)]) <|
  CertTree.branch 4 10 (CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,1,86,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 2 [(9,9,false,1,86,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,0,5,false)]) <|
  CertTree.step (.killDeg 8 9 22 false) .leaf) (CertTree.step (.pairStep 8 10 512 512 1 [(9,9,true,2,90,false)]) <|
  CertTree.step (.pairStep 8 9 512 512 2 [(9,9,false,1,22,false)]) <|
  CertTree.step (.pairStep 9 15 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 9 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 9 17 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 15 17 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 4 9 512 512 1 [(9,9,true,2,74,false)]) <|
  CertTree.step (.pairStep 4 16 512 512 1 [(9,9,true,1,86,false)]) <|
  CertTree.step (.pairStep 4 17 512 512 1 [(9,9,true,1,21,false)]) <|
  CertTree.step (.pairStep 16 17 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 0 4 512 512 2 [(9,9,false,2,21,false)]) <|
  CertTree.step (.pairStep 0 16 512 512 1 [(9,9,true,1,64,false)]) <|
  CertTree.step (.pairStep 2 4 512 512 1 [(9,9,true,0,66,false)]) <|
  CertTree.step (.pairStep 2 17 512 512 1 [(9,9,true,0,17,false)]) <|
  CertTree.step (.pairStep 4 8 512 512 1 [(9,9,true,1,86,false)]) <|
  CertTree.step (.pairStep 4 14 512 512 2 [(9,9,false,1,5,false)]) <|
  CertTree.step (.pairStep 6 17 512 512 2 [(9,9,false,2,8,false)]) <|
  CertTree.step (.pairStep 14 15 512 512 2 [(9,9,false,1,70,false)]) <|
  CertTree.step (.pairStep 14 16 512 512 1 [(9,9,true,1,16,false)]) <|
  CertTree.step (.pairStep 15 16 512 512 2 [(9,9,false,2,70,false)]) <|
  CertTree.step (.pairStep 5 6 512 512 1 [(9,9,true,2,1,false)]) <|
  CertTree.step (.pairStep 5 8 512 512 1 [(9,9,true,1,88,false)]) <|
  CertTree.step (.pairStep 8 15 512 512 1 [(9,9,true,2,16,false)]) <|
  CertTree.step (.pairStep 8 17 512 512 1 [(9,9,true,0,8,false)]) <|
  CertTree.step (.killDeg 8 9 4 false) .leaf)

theorem cert2_ok : tested 592022 cert2 = true := by decide +kernel

theorem contradiction_of_realized (s : ℕ) (hs : s ∈ [101012,108566,592022])
    {adj : I → I → Bool} (h : Realized (cfg s) (fun _ => 9) adj) : False := by
  have ex : ∃ t, tested s t = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact ⟨_,cert0_ok⟩
    · exact ⟨_,cert1_ok⟩
    · exact ⟨_,cert2_ok⟩
  obtain ⟨t,ht⟩ := ex
  exact checkCert_sound (cfg s) 9 init t ht (fun _ => 9) adj (fun _ => le_rfl) h (init_valid s h)
#print axioms contradiction_of_realized

end Five.Forced
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
