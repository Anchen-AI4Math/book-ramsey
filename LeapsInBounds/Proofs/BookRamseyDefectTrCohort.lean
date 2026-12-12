module
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch3x29
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch3x33
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch3x51
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch3x55
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch3x59
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch5x3
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch5x13
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch5x24
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch5x32
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch5x33
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch5x34
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch5x36
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch9x52
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch9x54
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch9x56
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch9x80
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch12x1
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch12x6
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch12x7
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch12x8
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch12x9
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch14x17
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch14x19
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch14x20
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch14x46
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch16x12
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch16x21
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch16x75
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch16x144
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch16x145
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch16x150
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch16x151
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch16x153
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch16x163
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch16x192
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch17x3
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch17x4
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch17x5
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch17x7
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch17x10
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch17x14
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch20x1
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch20x5
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch20x8
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch20x21
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch20x25
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch20x26
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch20x29
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch20x30
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch20x31
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch20x32
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch20x36
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch20x37
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch20x40
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch22x3
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch25x0
public import LeapsInBounds.Proofs.BookRamseyDefectTrBatch25x1
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort

def remainingBlocks (k : Form) : List ℕ := match k.val with
  | 3 => [17214087264,17214091328,17248159840,17248163904,17248163936]
  | 5 => [68294736,134883440,8658233440,8724817920,8724817984,8724818000,8724818016]
  | 9 => [17248160352,17248160864,17248163904,2199057999904]
  | 12 => [17214091328,17248160864,17248163936,2199057999904,2199057999906]
  | 14 => [8724557888,8724817984,8724818016,25904685120]
  | 16 => [67906624,68294736,202123328,8724809792,8724809794,8724815890,8724817922,8724817984,8725466208,17247767616]
  | 17 => [202123328,202123332,202385460,8658233440,8724818016,2199090767936]
  | 20 => [68294736,134883440,8590599248,8658233440,8724555872,8724557888,8724817936,8724817984,8724818000,8724818016,17247377472,17247511572,25770468368]
  | 22 => [34220128]
  | 25 => [68294736,8724288080]
  | _ => []

variable {r d : Mat}

theorem close3 (s : Layout r 3) (h : Frame r d) (ht : Tinted r) (a : ℕ)
    (ha : a ∈ remainingBlocks 3) : s.block ≠ Model.red a := by
  change a ∈ [17214087264,17214091328,17248159840,17248163904,17248163936] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · exact TrBatch3x29.close s h
  · exact TrBatch3x33.close s h
  · exact TrBatch3x51.close s h
  · exact TrBatch3x55.close s h ht
  · exact TrBatch3x59.close s h

theorem close5 (s : Layout r 5) (h : Frame r d) (a : ℕ)
    (ha : a ∈ remainingBlocks 5) : s.block ≠ Model.red a := by
  change a ∈ [68294736,134883440,8658233440,8724817920,8724817984,8724818000,8724818016] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TrBatch5x3.close s h
  · exact TrBatch5x13.close s h
  · exact TrBatch5x24.close s h
  · exact TrBatch5x32.close s h
  · exact TrBatch5x33.close s h
  · exact TrBatch5x34.close s h
  · exact TrBatch5x36.close s h

theorem close9 (s : Layout r 9) (h : Frame r d) (a : ℕ)
    (ha : a ∈ remainingBlocks 9) : s.block ≠ Model.red a := by
  change a ∈ [17248160352,17248160864,17248163904,2199057999904] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact TrBatch9x52.close s h
  · exact TrBatch9x54.close s h
  · exact TrBatch9x56.close s h
  · exact TrBatch9x80.close s h

theorem close12 (s : Layout r 12) (h : Frame r d) (a : ℕ)
    (ha : a ∈ remainingBlocks 12) : s.block ≠ Model.red a := by
  change a ∈ [17214091328,17248160864,17248163936,2199057999904,2199057999906] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · exact TrBatch12x1.close s h
  · exact TrBatch12x6.close s h
  · exact TrBatch12x7.close s h
  · exact TrBatch12x8.close s h
  · exact TrBatch12x9.close s h

theorem close14 (s : Layout r 14) (h : Frame r d) (a : ℕ)
    (ha : a ∈ remainingBlocks 14) : s.block ≠ Model.red a := by
  change a ∈ [8724557888,8724817984,8724818016,25904685120] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact TrBatch14x17.close s h
  · exact TrBatch14x19.close s h
  · exact TrBatch14x20.close s h
  · exact TrBatch14x46.close s h

theorem close16 (s : Layout r 16) (h : Frame r d) (a : ℕ)
    (ha : a ∈ remainingBlocks 16) : s.block ≠ Model.red a := by
  change a ∈ [67906624,68294736,202123328,8724809792,8724809794,8724815890,8724817922,8724817984,8725466208,17247767616] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TrBatch16x12.close s h
  · exact TrBatch16x21.close s h
  · exact TrBatch16x75.close s h
  · exact TrBatch16x144.close s h
  · exact TrBatch16x145.close s h
  · exact TrBatch16x150.close s h
  · exact TrBatch16x151.close s h
  · exact TrBatch16x153.close s h
  · exact TrBatch16x163.close s h
  · exact TrBatch16x192.close s h

theorem close17 (s : Layout r 17) (h : Frame r d) (ht : Tinted r) (a : ℕ)
    (ha : a ∈ remainingBlocks 17) : s.block ≠ Model.red a := by
  change a ∈ [202123328,202123332,202385460,8658233440,8724818016,2199090767936] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · exact TrBatch17x3.close s h ht
  · exact TrBatch17x4.close s h
  · exact TrBatch17x5.close s h
  · exact TrBatch17x7.close s h
  · exact TrBatch17x10.close s h ht
  · exact TrBatch17x14.close s h

theorem close20 (s : Layout r 20) (h : Frame r d) (a : ℕ)
    (ha : a ∈ remainingBlocks 20) : s.block ≠ Model.red a := by
  change a ∈ [68294736,134883440,8590599248,8658233440,8724555872,8724557888,8724817936,8724817984,8724818000,8724818016,17247377472,17247511572,25770468368] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TrBatch20x1.close s h
  · exact TrBatch20x5.close s h
  · exact TrBatch20x8.close s h
  · exact TrBatch20x21.close s h
  · exact TrBatch20x25.close s h
  · exact TrBatch20x26.close s h
  · exact TrBatch20x29.close s h
  · exact TrBatch20x30.close s h
  · exact TrBatch20x31.close s h
  · exact TrBatch20x32.close s h
  · exact TrBatch20x36.close s h
  · exact TrBatch20x37.close s h
  · exact TrBatch20x40.close s h

theorem close22 (s : Layout r 22) (h : Frame r d) (a : ℕ)
    (ha : a ∈ remainingBlocks 22) : s.block ≠ Model.red a := by
  change a ∈ [34220128] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl
  · exact TrBatch22x3.close s h

theorem close25 (s : Layout r 25) (h : Frame r d) (a : ℕ)
    (ha : a ∈ remainingBlocks 25) : s.block ≠ Model.red a := by
  change a ∈ [68294736,8724288080] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact TrBatch25x0.close s h
  · exact TrBatch25x1.close s h

theorem eliminate {k : Form} (s : Layout r k) (h : Frame r d) (ht : Tinted r)
    (a : ℕ) (ha : a ∈ remainingBlocks k) : s.block ≠ Model.red a := by
  have all : ∀ k : Form, remainingBlocks k = [] ∨ k = 3 ∨ k = 5 ∨ k = 9 ∨ k = 12 ∨ k = 14 ∨ k = 16 ∨ k = 17 ∨ k = 20 ∨ k = 22 ∨ k = 25 := by decide +kernel
  rcases all k with he|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [he] at ha
    contradiction
  · exact close3 s h ht a ha
  · exact close5 s h a ha
  · exact close9 s h a ha
  · exact close12 s h a ha
  · exact close14 s h a ha
  · exact close16 s h a ha
  · exact close17 s h ht a ha
  · exact close20 s h a ha
  · exact close22 s h a ha
  · exact close25 s h a ha

#print axioms eliminate
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort
