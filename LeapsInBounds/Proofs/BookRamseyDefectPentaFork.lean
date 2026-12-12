module
public import LeapsInBounds.Proofs.BookRamseyDefectPentaArcJoin
public import LeapsInBounds.Proofs.BookRamseyDefectPairs
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Fork
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000
abbrev p : QModel := designs[18].model
abbrev V := Fin p.n
abbrev R := List ℕ
def C : List ℕ := [3,4,24,32,192,256,1536,2048,4096,8192,49152,65536,131072,262144,524288]
theorem cells_eq : rootCells p = C := by decide +kernel
def L : List ℕ := [0,1,2,3,4,5,8,9,12,14,16,17,18,22,25]
def sz : List ℕ := [2,1,2,1,2,1,2,1,1,1,2,1,1,1,1]
def mask (v : V) := p.M.getD v.val 0
def cap (v : V) (i : ℕ) := p.hiCap (mask v) i
def bound (v : V) (j : ℕ) := sz.getD j 0 - if L.getD j 0 = mask v then 1 else 0
def degH (v : V) := 9 - bitCountN 5 (mask v)
variable {A : Fin 25 → Fin 25 → ℤ}
  {a : Fin p.m ≃ {u // u ∈ lowVertices A}}
  {b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}}
def rowOf (b : Fin p.n ≃ {u // u ∈ Finset.univ \ lowVertices A}) (v : V) :=
  highCounts (qm := p) b C v


def make (v : V) (r3 r5 r7 r8 r9 r11 r12 r13 r14 : ℕ) : List R :=
  let n0 := r3 + r5 + r7 + r11 + r14
  let r1 := cap v 0 - n0
  let n1 := r3 + r9 + r12 + r13
  let r2 := cap v 1 - n1
  let n2 := r5 + r8 + r9 + r13
  let r4 := cap v 2 - n2
  let n3 := r7 + r8 + r9 + r14
  let r6 := cap v 3 - n3
  let n4 := r11 + r12 + r13 + r14
  let r10 := cap v 4 - n4
  let s := r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 + r10 + r11 + r12 + r13 + r14
  let r0 := degH v - s
  if n0 ≤ cap v 0 ∧
      n1 ≤ cap v 1 ∧
      n2 ≤ cap v 2 ∧
      n3 ≤ cap v 3 ∧
      n4 ≤ cap v 4 ∧
      s ≤ degH v ∧
      r0 ≤ bound v 0 ∧
      r1 ≤ bound v 1 ∧
      r2 ≤ bound v 2 ∧
      r4 ≤ bound v 4 ∧
      r6 ≤ bound v 6 ∧
      r10 ≤ bound v 10
  then [[r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14]] else []

def domain (v : V) : List R :=
  (List.range (bound v 3 + 1)).flatMap fun r3 =>
  (List.range (bound v 5 + 1)).flatMap fun r5 =>
  (List.range (bound v 7 + 1)).flatMap fun r7 =>
  (List.range (bound v 8 + 1)).flatMap fun r8 =>
  (List.range (bound v 9 + 1)).flatMap fun r9 =>
  (List.range (bound v 11 + 1)).flatMap fun r11 =>
  (List.range (bound v 12 + 1)).flatMap fun r12 =>
  (List.range (bound v 13 + 1)).flatMap fun r13 =>
  (List.range (bound v 14 + 1)).flatMap fun r14 =>
  make v r3 r5 r7 r8 r9 r11 r12 r13 r14

theorem max_eq : ∀ v : V, ∀ j : Fin (rootCells p).length,
    rootMax p (mask v) j = bound v j.val := by decide +kernel

theorem labels_eq : ∀ j : Fin (rootCells p).length, rootLabel p j = L.getD j.val 0 := by
  decide +kernel

theorem caps_eq : ∀ v : V, ∀ i : Fin p.m, p.loCap (mask v) i.val = cap v i.val := by
  decide +kernel

theorem mem (v : V) (r : R) (hl : r.length = 15)
    (hb : ∀ j : Fin 15, r.getD j.val 0 ≤ bound v j.val)
    (hd : r.sum = degH v)
    (hm : ∀ i : Fin 5, (∑ j : Fin 15, if (L.getD j.val 0).testBit i.val then
      (r.getD j.val 0 : ℤ) else 0) = (cap v i.val : ℤ)) : r ∈ domain v := by
  have m0 := hm 0
  rw [Fin.sum_univ_def] at m0
  change 0 + ((r.getD 1 0 : ℤ) + (0 + ((r.getD 3 0 : ℤ) + (0 + ((r.getD 5 0 : ℤ) + (0 + ((r.getD 7 0 : ℤ) + (0 + (0 + (0 + ((r.getD 11 0 : ℤ) + (0 + (0 + ((r.getD 14 0 : ℤ) + (0))))))))))))))) = (cap v 0 : ℤ) at m0
  have m1 := hm 1
  rw [Fin.sum_univ_def] at m1
  change 0 + (0 + ((r.getD 2 0 : ℤ) + ((r.getD 3 0 : ℤ) + (0 + (0 + (0 + (0 + (0 + ((r.getD 9 0 : ℤ) + (0 + (0 + ((r.getD 12 0 : ℤ) + ((r.getD 13 0 : ℤ) + (0 + (0))))))))))))))) = (cap v 1 : ℤ) at m1
  have m2 := hm 2
  rw [Fin.sum_univ_def] at m2
  change 0 + (0 + (0 + (0 + ((r.getD 4 0 : ℤ) + ((r.getD 5 0 : ℤ) + (0 + (0 + ((r.getD 8 0 : ℤ) + ((r.getD 9 0 : ℤ) + (0 + (0 + (0 + ((r.getD 13 0 : ℤ) + (0 + (0))))))))))))))) = (cap v 2 : ℤ) at m2
  have m3 := hm 3
  rw [Fin.sum_univ_def] at m3
  change 0 + (0 + (0 + (0 + (0 + (0 + ((r.getD 6 0 : ℤ) + ((r.getD 7 0 : ℤ) + ((r.getD 8 0 : ℤ) + ((r.getD 9 0 : ℤ) + (0 + (0 + (0 + (0 + ((r.getD 14 0 : ℤ) + (0))))))))))))))) = (cap v 3 : ℤ) at m3
  have m4 := hm 4
  rw [Fin.sum_univ_def] at m4
  change 0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((r.getD 10 0 : ℤ) + ((r.getD 11 0 : ℤ) + ((r.getD 12 0 : ℤ) + ((r.getD 13 0 : ℤ) + ((r.getD 14 0 : ℤ) + (0))))))))))))))) = (cap v 4 : ℤ) at m4
  have he : r = [r.getD 0 0,r.getD 1 0,r.getD 2 0,r.getD 3 0,r.getD 4 0,r.getD 5 0,r.getD 6 0,r.getD 7 0,r.getD 8 0,r.getD 9 0,r.getD 10 0,r.getD 11 0,r.getD 12 0,r.getD 13 0,r.getD 14 0] := by
    apply List.ext_getElem
    · simpa using hl
    · intro i hi hj
      have ht : i < 15 := by omega
      interval_cases i <;> simp [List.getD_eq_getElem?_getD,hi]
  have ds := congrArg List.sum he
  simp only [List.sum_cons,List.sum_nil] at ds
  have h0 : r.getD 0 0 ≤ bound v 0 := hb 0
  have h1 : r.getD 1 0 ≤ bound v 1 := hb 1
  have h2 : r.getD 2 0 ≤ bound v 2 := hb 2
  have h3 : r.getD 3 0 ≤ bound v 3 := hb 3
  have h4 : r.getD 4 0 ≤ bound v 4 := hb 4
  have h5 : r.getD 5 0 ≤ bound v 5 := hb 5
  have h6 : r.getD 6 0 ≤ bound v 6 := hb 6
  have h7 : r.getD 7 0 ≤ bound v 7 := hb 7
  have h8 : r.getD 8 0 ≤ bound v 8 := hb 8
  have h9 : r.getD 9 0 ≤ bound v 9 := hb 9
  have h10 : r.getD 10 0 ≤ bound v 10 := hb 10
  have h11 : r.getD 11 0 ≤ bound v 11 := hb 11
  have h12 : r.getD 12 0 ≤ bound v 12 := hb 12
  have h13 : r.getD 13 0 ≤ bound v 13 := hb 13
  have h14 : r.getD 14 0 ≤ bound v 14 := hb 14
  unfold domain
  refine List.mem_flatMap.mpr ⟨r.getD 3 0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r.getD 5 0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r.getD 7 0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r.getD 8 0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r.getD 9 0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r.getD 11 0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r.getD 12 0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r.getD 13 0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r.getD 14 0,List.mem_range.mpr (by omega),?_⟩
  unfold make
  dsimp only
  rw [if_pos (by repeat' first | constructor | omega)]
  apply List.mem_singleton.mpr
  refine he.trans ?_
  simp only [List.cons.injEq]
  repeat' first | exact rfl | constructor | omega

theorem domain_row (hr : RealizedQuot p A a b) (v : V) : rowOf b v ∈ domain v := by
  unfold rowOf
  rw [← cells_eq]
  apply mem
  · change (C.map _).length = 15
    rw [List.length_map]; rfl
  · intro j
    exact (rootCounts_capacity hr v j).trans_eq (max_eq v j)
  · exact rootCounts_sum hr v
  · intro i
    have H := counts_mixed_bounds hr hr.partition v i (rootLabel p)
      (fun c w => (rootCells_hit p c w).mp)
    change (p.loCap (mask v) i.val : ℤ) ≤ _ ∧ _ ≤ (cap v i.val : ℤ) at H
    rw [show p.loCap (mask v) i.val = cap v i.val from caps_eq v i] at H
    simp_rw [labels_eq] at H
    exact le_antisymm H.2 H.1

end Five.Fork
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
