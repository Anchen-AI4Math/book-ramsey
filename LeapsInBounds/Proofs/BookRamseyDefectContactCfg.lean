module
public import LeapsInBounds.Proofs.BookRamseyDefectContactRows
public import LeapsInBounds.Proofs.WeightedEdgeCover
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient
open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator


namespace Five.Forced
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096


open WeightedEdgeCover

abbrev V := Fin p.n
abbrev I := Fin 18
def ext (j : I) : V := ⟨if j.val = 8 then 19 else j.val,by change _ < 20;split <;> omega⟩
def mask (i : ℕ) := p.M.getD (if i = 8 then 19 else i) 0
def tx (i : ℕ) := (17987 : ℕ).testBit (if i = 8 then 19 else i)
def bx (s i : ℕ) := s.testBit (if i = 8 then 19 else i)
def valZ (b : Bool) : ℤ := if b then 1 else 0
def full (s i : ℕ) := mask i + (if tx i then 32 else 0) + (if bx s i then 64 else 0)

def cap (s i a : ℕ) : ℤ :=
  if a < 5 then
    (p.hiCap (mask i) a : ℤ) - valZ (tx i) * valZ ((22 : ℕ).testBit a) -
      valZ (bx s i) * valZ ((6 : ℕ).testBit a)
  else if a = 5 then 4 - 2 * valZ (tx i) - bitCountN 5 (mask i &&& 22)
  else 4 - 2 * valZ (bx s i) - bitCountN 5 (mask i &&& 6)

def cfg (s : ℕ) : CapConfig 18 7 where
  M := full s
  minExtDeg := 0
  allowedDeg _ d := decide (d = 9)
  U i _ a := cap s i a
  K i j _ _ e := 4 - 2 * valZ e - bitCountN 5 (mask i &&& mask j) -
    valZ (tx i) * valZ (tx j) - valZ (bx s i) * valZ (bx s j)

def init : WeightedEdgeCover.State 18 where
  A := (List.range 18).map fun i => clearBit 262143 i
  F := List.replicate 18 0
  D := List.replicate 18 512

def tested (s : ℕ) (t : CertTree) := checkCert (cfg s) 9 init t

theorem fields : ∀ s ∈ [101012,108566,592022], ∀ i : I,
    bitCount 7 (full s i.val) ≤ 9 ∧
    (bitCount 7 (full s i.val) : ℤ) =
      (bitCountN 5 (mask i.val) : ℤ) + valZ (tx i.val) + valZ (bx s i.val) ∧
    (∀ j : Fin p.m, (full s i.val).testBit j.val = (mask i.val).testBit j.val) ∧
    (full s i.val).testBit 5 = tx i.val ∧ (full s i.val).testBit 6 = bx s i.val := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro s hs
  rcases hs with rfl|rfl|rfl <;> decide +kernel

theorem init_valid (s : ℕ) {adj : I → I → Bool} (h : Realized (cfg s) (fun _ => 9) adj) :
    StateValid (cfg s) init (fun _ => 9) adj := by
  have f : ∀ i : I, (init.D.getD i.val 0).testBit 9 = true ∧
      (∀ j : I, (init.F.getD i.val 0).testBit j.val = false ∧
        (init.A.getD i.val 0).testBit j.val = decide (i ≠ j)) := by decide +kernel
  refine ⟨rfl,rfl,rfl,fun i => (f i).1,?_,?_⟩
  · intro i j hij
    rw [((f i).2 j).2,decide_eq_true_eq]
    rintro rfl
    rw [h.loopless] at hij
    contradiction
  · intro i j hij
    rw [((f i).2 j).1] at hij
    contradiction
end Five.Forced
end LeapsInBounds.Proofs.BookRamseyDefectQuotient
