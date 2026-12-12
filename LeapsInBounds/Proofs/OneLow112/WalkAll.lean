module
public import LeapsInBounds.Proofs.OneLow112.WalkPilot
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Prefix
open LeapsInBounds.Proofs.BookRamseyOneLow112
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def accepted : List ℕ → Bool
  | [a,b,c,d,e,f,g] => walk7 a b c d e f g
  | _ => false

theorem prepend {x : List ℕ} {xs : List (List ℕ)}
    (u : accepted x = true) (v : xs.all accepted = true) :
    (x::xs).all accepted = true := by simp [u,v]

theorem row1200000 : walk7 1 2 0 0 0 0 0 = true := by decide +kernel
theorem row1110000 : walk7 1 1 1 0 0 0 0 = true := by decide +kernel
theorem row1101000 : walk7 1 1 0 1 0 0 0 = true := by decide +kernel
theorem row1100100 : walk7 1 1 0 0 1 0 0 = true := by decide +kernel
theorem row1100010 : walk7 1 1 0 0 0 1 0 = true := by decide +kernel
theorem row1100001 : walk7 1 1 0 0 0 0 1 = true := by decide +kernel
theorem row1020000 : walk7 1 0 2 0 0 0 0 = true := by decide +kernel
theorem row1011000 : walk7 1 0 1 1 0 0 0 = true := by decide +kernel
theorem row1010100 : walk7 1 0 1 0 1 0 0 = true := by decide +kernel
theorem row1010010 : walk7 1 0 1 0 0 1 0 = true := by decide +kernel
theorem row1010001 : walk7 1 0 1 0 0 0 1 = true := by decide +kernel
theorem row1002000 : walk7 1 0 0 2 0 0 0 = true := by decide +kernel
theorem row1001100 : walk7 1 0 0 1 1 0 0 = true := by decide +kernel
theorem row1001010 : walk7 1 0 0 1 0 1 0 = true := by decide +kernel
theorem row1001001 : walk7 1 0 0 1 0 0 1 = true := by decide +kernel
theorem row1000200 : walk7 1 0 0 0 2 0 0 = true := by decide +kernel
theorem row1000110 : walk7 1 0 0 0 1 1 0 = true := by decide +kernel
theorem row1000101 : walk7 1 0 0 0 1 0 1 = true := by decide +kernel
theorem row1000020 : walk7 1 0 0 0 0 2 0 = true := by decide +kernel
theorem row1000011 : walk7 1 0 0 0 0 1 1 = true := by decide +kernel
theorem row0210000 : walk7 0 2 1 0 0 0 0 = true := by decide +kernel
theorem row0201000 : walk7 0 2 0 1 0 0 0 = true := by decide +kernel
theorem row0200100 : walk7 0 2 0 0 1 0 0 = true := by decide +kernel
theorem row0200010 : walk7 0 2 0 0 0 1 0 = true := by decide +kernel
theorem row0200001 : walk7 0 2 0 0 0 0 1 = true := by decide +kernel
theorem row0120000 : walk7 0 1 2 0 0 0 0 = true := by decide +kernel
theorem row0111000 : walk7 0 1 1 1 0 0 0 = true := by decide +kernel
theorem row0110100 : walk7 0 1 1 0 1 0 0 = true := by decide +kernel
theorem row0110010 : walk7 0 1 1 0 0 1 0 = true := by decide +kernel
theorem row0110001 : walk7 0 1 1 0 0 0 1 = true := by decide +kernel
theorem row0102000 : walk7 0 1 0 2 0 0 0 = true := by decide +kernel
theorem row0101100 : walk7 0 1 0 1 1 0 0 = true := by decide +kernel
theorem row0101010 : walk7 0 1 0 1 0 1 0 = true := by decide +kernel
theorem row0101001 : walk7 0 1 0 1 0 0 1 = true := by decide +kernel
theorem row0100200 : walk7 0 1 0 0 2 0 0 = true := by decide +kernel
theorem row0100110 : walk7 0 1 0 0 1 1 0 = true := by decide +kernel
theorem row0100101 : walk7 0 1 0 0 1 0 1 = true := by decide +kernel
theorem row0100020 : walk7 0 1 0 0 0 2 0 = true := by decide +kernel
theorem row0100011 : walk7 0 1 0 0 0 1 1 = true := by decide +kernel
theorem row0030000 : walk7 0 0 3 0 0 0 0 = true := by decide +kernel
theorem row0021000 : walk7 0 0 2 1 0 0 0 = true := by decide +kernel
theorem row0020100 : walk7 0 0 2 0 1 0 0 = true := by decide +kernel
theorem row0020010 : walk7 0 0 2 0 0 1 0 = true := by decide +kernel
theorem row0020001 : walk7 0 0 2 0 0 0 1 = true := by decide +kernel
theorem row0012000 : walk7 0 0 1 2 0 0 0 = true := by decide +kernel
theorem row0011010 : walk7 0 0 1 1 0 1 0 = true := by decide +kernel
theorem row0011001 : walk7 0 0 1 1 0 0 1 = true := by decide +kernel
theorem row0010200 : walk7 0 0 1 0 2 0 0 = true := by decide +kernel
theorem row0010110 : walk7 0 0 1 0 1 1 0 = true := by decide +kernel
theorem row0010101 : walk7 0 0 1 0 1 0 1 = true := by decide +kernel
theorem row0010020 : walk7 0 0 1 0 0 2 0 = true := by decide +kernel
theorem row0010011 : walk7 0 0 1 0 0 1 1 = true := by decide +kernel
theorem row0003000 : walk7 0 0 0 3 0 0 0 = true := by decide +kernel
theorem row0002100 : walk7 0 0 0 2 1 0 0 = true := by decide +kernel
theorem row0002010 : walk7 0 0 0 2 0 1 0 = true := by decide +kernel
theorem row0002001 : walk7 0 0 0 2 0 0 1 = true := by decide +kernel
theorem row0001200 : walk7 0 0 0 1 2 0 0 = true := by decide +kernel
theorem row0001110 : walk7 0 0 0 1 1 1 0 = true := by decide +kernel
theorem row0001101 : walk7 0 0 0 1 1 0 1 = true := by decide +kernel
theorem row0001020 : walk7 0 0 0 1 0 2 0 = true := by decide +kernel
theorem row0001011 : walk7 0 0 0 1 0 1 1 = true := by decide +kernel
theorem row0000300 : walk7 0 0 0 0 3 0 0 = true := by decide +kernel
theorem row0000210 : walk7 0 0 0 0 2 1 0 = true := by decide +kernel
theorem row0000120 : walk7 0 0 0 0 1 2 0 = true := by decide +kernel
theorem row0000111 : walk7 0 0 0 0 1 1 1 = true := by decide +kernel
theorem row0000021 : walk7 0 0 0 0 0 2 1 = true := by decide +kernel

theorem all_rows : r0s.all accepted = true := by
  rw [show r0s = [[0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 2, 0], [0, 0, 0, 0, 2, 0, 1], [0, 0, 0, 0, 2, 1, 0], [0, 0, 0, 0, 3, 0, 0], [0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 1, 0, 2, 0], [0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 1, 2, 0, 0], [0, 0, 0, 2, 0, 0, 1], [0, 0, 0, 2, 0, 1, 0], [0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 3, 0, 0, 0], [0, 0, 1, 0, 0, 1, 1], [0, 0, 1, 0, 0, 2, 0], [0, 0, 1, 0, 1, 0, 1], [0, 0, 1, 0, 1, 1, 0], [0, 0, 1, 0, 2, 0, 0], [0, 0, 1, 1, 0, 0, 1], [0, 0, 1, 1, 0, 1, 0], [0, 0, 1, 1, 1, 0, 0], [0, 0, 1, 2, 0, 0, 0], [0, 0, 2, 0, 0, 0, 1], [0, 0, 2, 0, 0, 1, 0], [0, 0, 2, 0, 1, 0, 0], [0, 0, 2, 1, 0, 0, 0], [0, 0, 3, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 2, 0], [0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 1, 0], [0, 1, 0, 0, 2, 0, 0], [0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 1, 0, 0], [0, 1, 0, 2, 0, 0, 0], [0, 1, 1, 0, 0, 0, 1], [0, 1, 1, 0, 0, 1, 0], [0, 1, 1, 0, 1, 0, 0], [0, 1, 1, 1, 0, 0, 0], [0, 1, 2, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 1], [0, 2, 0, 0, 0, 1, 0], [0, 2, 0, 0, 1, 0, 0], [0, 2, 0, 1, 0, 0, 0], [0, 2, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 2, 0], [1, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 1, 1, 0], [1, 0, 0, 0, 2, 0, 0], [1, 0, 0, 1, 0, 0, 1], [1, 0, 0, 1, 0, 1, 0], [1, 0, 0, 1, 1, 0, 0], [1, 0, 0, 2, 0, 0, 0], [1, 0, 1, 0, 0, 0, 1], [1, 0, 1, 0, 0, 1, 0], [1, 0, 1, 0, 1, 0, 0], [1, 0, 1, 1, 0, 0, 0], [1, 0, 2, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 1], [1, 1, 0, 0, 0, 1, 0], [1, 1, 0, 0, 1, 0, 0], [1, 1, 0, 1, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0], [1, 2, 0, 0, 0, 0, 0]] by decide]
  exact (prepend (x := [0, 0, 0, 0, 0, 2, 1]) row0000021
    (prepend (x := [0, 0, 0, 0, 1, 1, 1]) row0000111
    (prepend (x := [0, 0, 0, 0, 1, 2, 0]) row0000120
    (prepend (x := [0, 0, 0, 0, 2, 0, 1]) pilot0
    (prepend (x := [0, 0, 0, 0, 2, 1, 0]) row0000210
    (prepend (x := [0, 0, 0, 0, 3, 0, 0]) row0000300
    (prepend (x := [0, 0, 0, 1, 0, 1, 1]) row0001011
    (prepend (x := [0, 0, 0, 1, 0, 2, 0]) row0001020
    (prepend (x := [0, 0, 0, 1, 1, 0, 1]) row0001101
    (prepend (x := [0, 0, 0, 1, 1, 1, 0]) row0001110
    (prepend (x := [0, 0, 0, 1, 2, 0, 0]) row0001200
    (prepend (x := [0, 0, 0, 2, 0, 0, 1]) row0002001
    (prepend (x := [0, 0, 0, 2, 0, 1, 0]) row0002010
    (prepend (x := [0, 0, 0, 2, 1, 0, 0]) row0002100
    (prepend (x := [0, 0, 0, 3, 0, 0, 0]) row0003000
    (prepend (x := [0, 0, 1, 0, 0, 1, 1]) row0010011
    (prepend (x := [0, 0, 1, 0, 0, 2, 0]) row0010020
    (prepend (x := [0, 0, 1, 0, 1, 0, 1]) row0010101
    (prepend (x := [0, 0, 1, 0, 1, 1, 0]) row0010110
    (prepend (x := [0, 0, 1, 0, 2, 0, 0]) row0010200
    (prepend (x := [0, 0, 1, 1, 0, 0, 1]) row0011001
    (prepend (x := [0, 0, 1, 1, 0, 1, 0]) row0011010
    (prepend (x := [0, 0, 1, 1, 1, 0, 0]) pilot3
    (prepend (x := [0, 0, 1, 2, 0, 0, 0]) row0012000
    (prepend (x := [0, 0, 2, 0, 0, 0, 1]) row0020001
    (prepend (x := [0, 0, 2, 0, 0, 1, 0]) row0020010
    (prepend (x := [0, 0, 2, 0, 1, 0, 0]) row0020100
    (prepend (x := [0, 0, 2, 1, 0, 0, 0]) row0021000
    (prepend (x := [0, 0, 3, 0, 0, 0, 0]) row0030000
    (prepend (x := [0, 1, 0, 0, 0, 1, 1]) row0100011
    (prepend (x := [0, 1, 0, 0, 0, 2, 0]) row0100020
    (prepend (x := [0, 1, 0, 0, 1, 0, 1]) row0100101
    (prepend (x := [0, 1, 0, 0, 1, 1, 0]) row0100110
    (prepend (x := [0, 1, 0, 0, 2, 0, 0]) row0100200
    (prepend (x := [0, 1, 0, 1, 0, 0, 1]) row0101001
    (prepend (x := [0, 1, 0, 1, 0, 1, 0]) row0101010
    (prepend (x := [0, 1, 0, 1, 1, 0, 0]) row0101100
    (prepend (x := [0, 1, 0, 2, 0, 0, 0]) row0102000
    (prepend (x := [0, 1, 1, 0, 0, 0, 1]) row0110001
    (prepend (x := [0, 1, 1, 0, 0, 1, 0]) row0110010
    (prepend (x := [0, 1, 1, 0, 1, 0, 0]) row0110100
    (prepend (x := [0, 1, 1, 1, 0, 0, 0]) row0111000
    (prepend (x := [0, 1, 2, 0, 0, 0, 0]) row0120000
    (prepend (x := [0, 2, 0, 0, 0, 0, 1]) row0200001
    (prepend (x := [0, 2, 0, 0, 0, 1, 0]) row0200010
    (prepend (x := [0, 2, 0, 0, 1, 0, 0]) row0200100
    (prepend (x := [0, 2, 0, 1, 0, 0, 0]) row0201000
    (prepend (x := [0, 2, 1, 0, 0, 0, 0]) row0210000
    (prepend (x := [1, 0, 0, 0, 0, 1, 1]) row1000011
    (prepend (x := [1, 0, 0, 0, 0, 2, 0]) row1000020
    (prepend (x := [1, 0, 0, 0, 1, 0, 1]) row1000101
    (prepend (x := [1, 0, 0, 0, 1, 1, 0]) row1000110
    (prepend (x := [1, 0, 0, 0, 2, 0, 0]) row1000200
    (prepend (x := [1, 0, 0, 1, 0, 0, 1]) row1001001
    (prepend (x := [1, 0, 0, 1, 0, 1, 0]) row1001010
    (prepend (x := [1, 0, 0, 1, 1, 0, 0]) row1001100
    (prepend (x := [1, 0, 0, 2, 0, 0, 0]) row1002000
    (prepend (x := [1, 0, 1, 0, 0, 0, 1]) row1010001
    (prepend (x := [1, 0, 1, 0, 0, 1, 0]) row1010010
    (prepend (x := [1, 0, 1, 0, 1, 0, 0]) row1010100
    (prepend (x := [1, 0, 1, 1, 0, 0, 0]) row1011000
    (prepend (x := [1, 0, 2, 0, 0, 0, 0]) row1020000
    (prepend (x := [1, 1, 0, 0, 0, 0, 1]) row1100001
    (prepend (x := [1, 1, 0, 0, 0, 1, 0]) row1100010
    (prepend (x := [1, 1, 0, 0, 1, 0, 0]) row1100100
    (prepend (x := [1, 1, 0, 1, 0, 0, 0]) row1101000
    (prepend (x := [1, 1, 1, 0, 0, 0, 0]) row1110000
    (prepend (x := [1, 2, 0, 0, 0, 0, 0]) row1200000
    (show ([] : List (List ℕ)).all accepted = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end LeapsInBounds.Proofs.OneLow112.Prefix
