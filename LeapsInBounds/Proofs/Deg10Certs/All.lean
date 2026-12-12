module

public import LeapsInBounds.Proofs.Deg10Certs.Chunk00
public import LeapsInBounds.Proofs.Deg10Certs.Chunk01
public import LeapsInBounds.Proofs.Deg10Certs.Chunk02
public import LeapsInBounds.Proofs.Deg10Certs.Chunk03
public import LeapsInBounds.Proofs.Deg10Certs.Chunk04
public import LeapsInBounds.Proofs.Deg10Certs.Chunk05
public import LeapsInBounds.Proofs.Deg10Certs.Chunk06
public import LeapsInBounds.Proofs.Deg10Certs.Chunk07
public import LeapsInBounds.Proofs.Deg10Certs.Chunk08

@[expose] public section

namespace LeapsInBounds.Proofs.Deg10Certs

open LeapsInBounds.Proofs.WeightedEdgeCover

def allEntries : List (ℕ × List ℕ) :=
  Chunk00.entries ++
  Chunk01.entries ++
  Chunk02.entries ++
  Chunk03.entries ++
  Chunk04.entries ++
  Chunk05.entries ++
  Chunk06.entries ++
  Chunk07.entries ++
  Chunk08.entries

theorem exclude_of_all_mem {g : ℕ} {M : List ℕ} (hmem : (g, M) ∈ allEntries) :
    ∃ cert : CertTree, checkLongCase g M cert = true := by
  unfold allEntries at hmem
  simp only [List.append_assoc] at hmem
  rcases List.mem_append.mp hmem with hm | hmem
  · exact Chunk00.exclude_of_mem hm
  rcases List.mem_append.mp hmem with hm | hmem
  · exact Chunk01.exclude_of_mem hm
  rcases List.mem_append.mp hmem with hm | hmem
  · exact Chunk02.exclude_of_mem hm
  rcases List.mem_append.mp hmem with hm | hmem
  · exact Chunk03.exclude_of_mem hm
  rcases List.mem_append.mp hmem with hm | hmem
  · exact Chunk04.exclude_of_mem hm
  rcases List.mem_append.mp hmem with hm | hmem
  · exact Chunk05.exclude_of_mem hm
  rcases List.mem_append.mp hmem with hm | hmem
  · exact Chunk06.exclude_of_mem hm
  rcases List.mem_append.mp hmem with hm | hmem
  · exact Chunk07.exclude_of_mem hm
  exact Chunk08.exclude_of_mem hmem

#print axioms exclude_of_all_mem

end LeapsInBounds.Proofs.Deg10Certs
