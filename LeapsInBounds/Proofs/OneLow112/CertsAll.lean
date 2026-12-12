module

public import LeapsInBounds.Proofs.OneLow112.CertChunk00
public import LeapsInBounds.Proofs.OneLow112.CertChunk01
public import LeapsInBounds.Proofs.OneLow112.CertChunk02
public import LeapsInBounds.Proofs.OneLow112.CertChunk03
public import LeapsInBounds.Proofs.OneLow112.CertChunk04
public import LeapsInBounds.Proofs.OneLow112.CertChunk05
public import LeapsInBounds.Proofs.OneLow112.CertChunk06
public import LeapsInBounds.Proofs.OneLow112.CertChunk07
public import LeapsInBounds.Proofs.OneLow112.CertChunk08
public import LeapsInBounds.Proofs.OneLow112.CertChunk09
public import LeapsInBounds.Proofs.OneLow112.CertChunk10
public import LeapsInBounds.Proofs.OneLow112.CertChunk11
public import LeapsInBounds.Proofs.OneLow112.CertChunk12
public import LeapsInBounds.Proofs.OneLow112.CertChunk13
public import LeapsInBounds.Proofs.OneLow112.CertChunk14
public import LeapsInBounds.Proofs.OneLow112.CertChunk15
public import LeapsInBounds.Proofs.OneLow112.CertChunk16
public import LeapsInBounds.Proofs.OneLow112.CertChunk17
public import LeapsInBounds.Proofs.OneLow112.CertChunk18
public import LeapsInBounds.Proofs.OneLow112.CertChunk19
public import LeapsInBounds.Proofs.OneLow112.CertChunk20
public import LeapsInBounds.Proofs.OneLow112.CertChunk21
public import LeapsInBounds.Proofs.OneLow112.CertChunk22
public import LeapsInBounds.Proofs.OneLow112.CertChunk23
public import LeapsInBounds.Proofs.OneLow112.CertChunk24
public import LeapsInBounds.Proofs.OneLow112.CertChunk25
public import LeapsInBounds.Proofs.OneLow112.CertChunk26
public import LeapsInBounds.Proofs.OneLow112.CertChunk27
public import LeapsInBounds.Proofs.OneLow112.CertChunk28
public import LeapsInBounds.Proofs.OneLow112.CertChunk29
public import LeapsInBounds.Proofs.OneLow112.CertChunk30
public import LeapsInBounds.Proofs.OneLow112.CertChunk31
public import LeapsInBounds.Proofs.OneLow112.CertChunk32
public import LeapsInBounds.Proofs.OneLow112.CertChunk33
public import LeapsInBounds.Proofs.OneLow112.CertChunk34
public import LeapsInBounds.Proofs.OneLow112.CertChunk35
public import LeapsInBounds.Proofs.OneLow112.CertChunk36
public import LeapsInBounds.Proofs.OneLow112.CertChunk37
public import LeapsInBounds.Proofs.OneLow112.CertChunk38
public import LeapsInBounds.Proofs.OneLow112.CertChunk39
public import LeapsInBounds.Proofs.OneLow112.CertChunk40
public import LeapsInBounds.Proofs.OneLow112.CertChunk41
public import LeapsInBounds.Proofs.OneLow112.CertChunk42
public import LeapsInBounds.Proofs.OneLow112.CertChunk43
public import LeapsInBounds.Proofs.OneLow112.CertChunk44
public import LeapsInBounds.Proofs.OneLow112.CertChunk45
public import LeapsInBounds.Proofs.OneLow112.CertChunk46
public import LeapsInBounds.Proofs.OneLow112.CertChunk47
public import LeapsInBounds.Proofs.OneLow112.CertChunk48
public import LeapsInBounds.Proofs.OneLow112.CertChunk49
public import LeapsInBounds.Proofs.OneLow112.CertChunk50
public import LeapsInBounds.Proofs.OneLow112.CertChunk51
public import LeapsInBounds.Proofs.OneLow112.CertChunk52
public import LeapsInBounds.Proofs.OneLow112.CertChunk53
public import LeapsInBounds.Proofs.OneLow112.CertChunk54
public import LeapsInBounds.Proofs.OneLow112.CertChunk55
public import LeapsInBounds.Proofs.OneLow112.CertChunk56
public import LeapsInBounds.Proofs.OneLow112.CertChunk57
public import LeapsInBounds.Proofs.OneLow112.CertChunk58
public import LeapsInBounds.Proofs.OneLow112.CertChunk59
public import LeapsInBounds.Proofs.OneLow112.CertChunk60
public import LeapsInBounds.Proofs.OneLow112.CertChunk61
public import LeapsInBounds.Proofs.OneLow112.CertChunk62
public import LeapsInBounds.Proofs.OneLow112.CertChunk63

@[expose] public section

namespace LeapsInBounds.Proofs.OneLow112

open LeapsInBounds.Proofs.BookRamseyOneLow112

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
def certSep00 : List ℕ × Cert112 := ([11, 21, 38, 41, 50, 69, 74, 76, 82, 97, 145, 146, 148, 164, 168, 200], (.pairElim 0 1 true 0 3 false (.pairElim 0 3 true 0 3 false (.pairElim 0 5 true 0 3 false (.pairElim 0 7 true 0 12 false (.pairElim 0 7 false 1 130 false .leaf))))))
def certSep01 : List ℕ × Cert112 := ([11, 21, 37, 38, 41, 73, 74, 82, 88, 97, 140, 146, 148, 162, 176, 196], (.killOne 8 56 false))
def certSep02 : List ℕ × Cert112 := ([7, 25, 37, 41, 52, 73, 74, 82, 82, 104, 140, 146, 148, 162, 164, 193], (.killOne 0 7 false))
def certSep03 : List ℕ × Cert112 := ([7, 21, 41, 42, 50, 73, 76, 82, 82, 97, 138, 145, 148, 164, 164, 200], (.killOne 0 7 false))
def certSep04 : List ℕ × Cert112 := ([7, 21, 41, 41, 50, 74, 74, 76, 81, 100, 146, 148, 152, 162, 164, 193], (.killOne 0 7 false))
def certSep05 : List ℕ × Cert112 := ([7, 13, 42, 42, 49, 73, 73, 82, 82, 100, 146, 148, 152, 161, 164, 196], (.killOne 0 7 false))
def certSep06 : List ℕ × Cert112 := ([7, 21, 41, 42, 49, 73, 74, 82, 84, 98, 140, 146, 152, 164, 164, 193], (.killOne 0 7 false))
def certSep07 : List ℕ × Cert112 := ([7, 25, 37, 41, 42, 73, 74, 82, 84, 100, 140, 146, 148, 162, 176, 193], (.killOne 0 7 false))
def certSep08 : List ℕ × Cert112 := ([7, 21, 41, 44, 50, 73, 74, 82, 84, 97, 138, 145, 152, 162, 164, 196], (.killOne 0 7 false))
def certSep09 : List ℕ × Cert112 := ([7, 25, 37, 41, 50, 73, 74, 81, 82, 100, 140, 146, 148, 162, 168, 196], (.killOne 0 7 false))
def certSep10 : List ℕ × Cert112 := ([7, 26, 37, 41, 50, 73, 76, 81, 82, 100, 138, 148, 148, 161, 162, 200], (.killOne 0 7 false))
def certSep11 : List ℕ × Cert112 := ([7, 25, 37, 42, 52, 73, 76, 81, 82, 98, 137, 146, 148, 162, 164, 200], (.killOne 0 7 false))
def certSep12 : List ℕ × Cert112 := ([7, 25, 37, 42, 49, 73, 76, 82, 82, 104, 138, 148, 148, 161, 164, 194], (.killOne 0 7 false))
def certSep13 : List ℕ × Cert112 := ([7, 25, 41, 44, 49, 74, 74, 81, 82, 100, 137, 148, 148, 162, 162, 196], (.killOne 0 7 false))
def certSep14 : List ℕ × Cert112 := ([11, 13, 37, 38, 49, 73, 74, 84, 88, 98, 145, 146, 148, 164, 168, 194], (.killOne 8 56 false))
def certSep15 : List ℕ × Cert112 := ([7, 37, 41, 42, 50, 73, 76, 81, 84, 98, 138, 145, 146, 148, 164, 200], (.killOne 0 7 false))
def certSep16 : List ℕ × Cert112 := ([11, 13, 37, 42, 50, 70, 73, 81, 84, 98, 145, 146, 152, 164, 168, 196], (.pairElim 0 1 true 0 3 false (.pairElim 0 3 true 0 3 false (.pairElim 0 6 true 0 3 false (.pairElim 0 10 true 0 3 false (.pairElim 0 14 false 1 6 false (.pairElim 1 2 true 0 5 false (.pairElim 1 3 true 0 12 false (.pairElim 1 6 true 0 12 false (.pairElim 1 8 true 0 12 false (.pairElim 1 11 true 1 130 false (.pairElim 1 12 true 0 12 false (.pairElim 1 14 false 1 4 false (.pairElim 3 9 true 0 96 false (.pairElim 3 14 true 2 8 false (.pairElim 3 14 false 1 20 false .leaf))))))))))))))))
def certSep17 : List ℕ × Cert112 := ([11, 21, 37, 41, 52, 70, 73, 74, 82, 100, 140, 146, 152, 161, 162, 208], (.killOne 4 56 false))
def certSep18 : List ℕ × Cert112 := ([11, 21, 37, 41, 42, 70, 76, 81, 82, 100, 145, 146, 152, 162, 164, 200], (.pairElim 0 4 true 0 3 false (.pairElim 4 5 true 0 6 false (.pairElim 4 6 true 0 12 false (.pairElim 4 6 false 1 48 false .leaf)))))
def certSep19 : List ℕ × Cert112 := ([11, 21, 37, 38, 49, 73, 76, 82, 82, 100, 137, 148, 152, 162, 162, 200], (.killOne 4 56 false))
def certSep20 : List ℕ × Cert112 := ([11, 21, 37, 38, 42, 73, 76, 82, 82, 97, 137, 146, 148, 164, 176, 200], (.killOne 14 56 false))
def certSep21 : List ℕ × Cert112 := ([11, 21, 37, 38, 50, 73, 74, 82, 84, 97, 140, 145, 152, 162, 168, 196], (.pairElim 0 1 true 0 3 false (.pairElim 0 2 true 0 3 false (.pairElim 0 5 true 0 3 false (.pairElim 0 9 false 1 130 false (.pairElim 0 10 true 0 12 false (.pairElim 0 11 true 0 3 false (.pairElim 0 12 false 1 2 false (.pairElim 0 15 false 1 2 false (.pairElim 1 12 true 0 24 false (.pairElim 5 12 true 2 8 false (.pairElim 6 12 true 2 8 false (.pairElim 8 12 true 0 24 false (.pairElim 9 10 false 1 97 false (.pairElim 9 11 true 0 129 false (.pairElim 9 12 false 1 96 false (.pairElim 10 12 true 0 0 true (.pairElim 11 12 true 0 24 false (.pairElim 12 15 false 1 32 false (.pairElim 0 12 true 0 0 true .leaf))))))))))))))))))))
def certSep22 : List ℕ × Cert112 := ([11, 21, 37, 41, 50, 70, 73, 82, 84, 100, 140, 145, 152, 162, 162, 200], (.pairElim 0 1 true 0 3 false (.pairElim 0 2 true 0 3 false (.pairElim 0 3 true 0 3 false (.pairElim 0 5 true 0 3 false (.pairElim 0 6 true 0 3 false (.pairElim 0 10 true 0 12 false (.pairElim 0 10 false 1 146 false .leaf))))))))
def certSep23 : List ℕ × Cert112 := ([11, 21, 37, 41, 49, 73, 74, 76, 82, 98, 134, 146, 152, 164, 164, 208], (.killOne 15 193 false))
def certSep24 : List ℕ × Cert112 := ([11, 21, 37, 41, 50, 70, 76, 81, 88, 98, 137, 146, 148, 164, 168, 194], (.killOne 15 193 false))
def certSep25 : List ℕ × Cert112 := ([11, 21, 37, 44, 50, 70, 73, 73, 84, 98, 145, 146, 152, 164, 168, 194], (.pairElim 0 2 true 0 3 false (.pairElim 0 3 true 0 12 false (.pairElim 0 4 false 2 112 false (.pairElim 0 6 true 0 3 false (.pairElim 0 7 true 0 3 false (.pairElim 0 7 false 1 18 false .leaf)))))))
def certSep26 : List ℕ × Cert112 := ([11, 21, 37, 42, 50, 70, 73, 73, 88, 98, 140, 146, 148, 161, 164, 208], (.killOne 5 70 false))
def certSep27 : List ℕ × Cert112 := ([11, 21, 37, 42, 49, 70, 73, 81, 82, 104, 140, 146, 152, 162, 164, 196], (.pairElim 3 9 true 0 40 false (.pairElim 4 9 true 0 48 false (.pairElim 6 9 true 0 72 false (.pairElim 7 9 true 0 96 false (.pairElim 8 9 true 0 96 false (.pairElim 9 12 true 0 24 false (.pairElim 9 13 true 0 96 false (.pairElim 9 13 false 1 4 false .leaf)))))))))
def certSep28 : List ℕ × Cert112 := ([11, 21, 37, 42, 50, 73, 76, 82, 84, 97, 134, 145, 152, 164, 168, 194], (.pairElim 0 1 true 0 3 false (.pairElim 0 2 true 0 3 false (.pairElim 0 5 true 0 3 false (.pairElim 0 6 true 0 12 false (.pairElim 0 11 true 0 3 false (.pairElim 0 12 false 1 2 false (.pairElim 0 14 false 1 2 false (.pairElim 3 6 true 0 12 false (.pairElim 5 9 true 0 65 false (.pairElim 5 10 false 2 134 false (.pairElim 5 11 true 0 129 false (.pairElim 5 12 true 2 8 false (.pairElim 5 14 false 1 6 false (.pairElim 6 12 true 0 12 false (.pairElim 6 14 true 2 8 false (.pairElim 6 14 false 1 68 false .leaf)))))))))))))))))
def certSep29 : List ℕ × Cert112 := ([11, 21, 38, 41, 49, 69, 74, 76, 82, 97, 146, 146, 148, 164, 168, 200], (.killOne 2 38 false))
def certSep30 : List ℕ × Cert112 := ([11, 21, 38, 41, 41, 69, 76, 82, 82, 100, 145, 146, 152, 162, 164, 200], (.pairElim 0 1 true 0 3 false (.pairElim 0 3 true 0 3 false (.pairElim 0 4 true 0 3 false (.pairElim 0 5 true 0 3 false (.pairElim 0 6 true 0 12 false (.pairElim 0 6 false 1 130 false .leaf)))))))
def certSep31 : List ℕ × Cert112 := ([11, 21, 38, 41, 49, 73, 74, 82, 84, 100, 140, 145, 152, 162, 162, 196], (.killOne 0 7 false))
def certSep32 : List ℕ × Cert112 := ([11, 25, 37, 41, 50, 69, 76, 81, 82, 98, 138, 148, 148, 162, 164, 200], (.killOne 0 7 false))
def certSep33 : List ℕ × Cert112 := ([11, 22, 37, 37, 50, 73, 73, 76, 84, 98, 138, 145, 152, 162, 164, 208], (.killOne 4 56 false))
def certSep34 : List ℕ × Cert112 := ([11, 21, 41, 41, 50, 70, 74, 81, 88, 100, 133, 146, 148, 162, 164, 200], (.pairElim 0 2 true 0 3 false (.pairElim 0 3 true 0 3 false (.pairElim 0 7 false 1 6 false (.pairElim 0 8 false 1 6 false (.pairElim 1 8 true 0 24 false (.pairElim 2 4 true 0 48 false (.pairElim 2 8 true 0 24 false (.pairElim 3 4 true 0 48 false (.pairElim 3 8 true 0 24 false (.pairElim 4 8 true 0 16 false (.pairElim 6 8 true 0 24 false (.pairElim 7 8 true 0 0 true (.pairElim 8 9 true 0 96 false (.pairElim 8 9 false 1 128 false .leaf)))))))))))))))
def certSep35 : List ℕ × Cert112 := ([11, 21, 38, 42, 49, 73, 73, 82, 84, 100, 133, 146, 152, 162, 164, 200], (.killOne 4 49 false))
def certSep36 : List ℕ × Cert112 := ([11, 21, 38, 41, 52, 69, 73, 74, 82, 98, 145, 146, 152, 164, 168, 196], (.pairElim 0 1 true 0 3 false (.pairElim 0 3 true 0 3 false (.pairElim 0 5 true 0 3 false (.pairElim 0 6 true 0 3 false (.pairElim 0 6 false 1 130 false .leaf))))))
def certSep37 : List ℕ × Cert112 := ([11, 21, 41, 41, 49, 70, 74, 82, 88, 100, 133, 146, 148, 162, 164, 200], (.killOne 10 193 false))
def certSep38 : List ℕ × Cert112 := ([11, 21, 41, 44, 49, 69, 70, 82, 88, 98, 138, 146, 148, 161, 164, 200], (.killOne 13 193 false))
def certSep39 : List ℕ × Cert112 := ([11, 21, 41, 42, 49, 70, 73, 82, 82, 100, 140, 145, 146, 164, 164, 200], (.killOne 0 7 false))
def certSep40 : List ℕ × Cert112 := ([11, 21, 42, 44, 49, 70, 73, 73, 88, 98, 145, 146, 148, 162, 164, 196], (.killOne 0 7 false))
def certSep41 : List ℕ × Cert112 := ([11, 25, 37, 37, 49, 70, 74, 76, 81, 98, 146, 146, 148, 164, 168, 200], (.killOne 15 193 false))
def certSep42 : List ℕ × Cert112 := ([11, 22, 37, 41, 50, 69, 76, 81, 88, 98, 138, 145, 148, 162, 164, 200], (.killOne 8 56 false))
def certSep43 : List ℕ × Cert112 := ([11, 22, 37, 41, 49, 69, 74, 82, 84, 100, 140, 145, 152, 162, 162, 200], (.pairElim 0 2 true 0 3 false (.pairElim 0 3 true 0 3 false (.pairElim 0 5 true 0 3 false (.pairElim 0 6 true 0 3 false (.pairElim 0 10 true 0 12 false (.pairElim 0 13 true 0 3 false (.pairElim 0 14 true 0 3 false (.pairElim 0 14 false 1 16 false .leaf)))))))))
def certSep44 : List ℕ × Cert112 := ([11, 22, 41, 41, 50, 69, 69, 82, 84, 98, 138, 145, 152, 164, 164, 200], (.killOne 1 14 false))
def certSep45 : List ℕ × Cert112 := ([11, 25, 37, 38, 49, 69, 73, 76, 82, 98, 146, 146, 148, 168, 168, 196], (.pairElim 0 1 true 0 3 false (.pairElim 0 2 true 0 3 false (.pairElim 0 5 true 0 3 false (.pairElim 0 6 true 0 3 false (.pairElim 0 7 true 0 12 false (.pairElim 0 7 false 1 130 false .leaf)))))))
def certSep46 : List ℕ × Cert112 := ([11, 25, 37, 37, 50, 73, 74, 76, 82, 100, 145, 146, 148, 162, 168, 196], (.killOne 0 7 false))
def certSep47 : List ℕ × Cert112 := ([11, 25, 37, 38, 50, 69, 76, 81, 82, 98, 138, 145, 148, 164, 168, 200], (.pairElim 0 1 true 0 3 false (.pairElim 0 2 true 0 3 false (.pairElim 0 5 true 0 3 false (.pairElim 0 6 true 0 12 false (.pairElim 0 6 false 1 130 false .leaf))))))
def certSep48 : List ℕ × Cert112 := ([11, 37, 38, 41, 50, 69, 73, 82, 84, 100, 140, 145, 146, 152, 162, 200], (.pairElim 0 1 true 0 3 false (.pairElim 0 2 true 0 3 false (.pairElim 0 3 true 0 3 false (.pairElim 0 5 true 0 3 false (.pairElim 0 6 true 0 3 false (.pairElim 0 10 true 0 12 false (.pairElim 0 10 false 1 146 false .leaf))))))))
def certSep49 : List ℕ × Cert112 := ([11, 37, 37, 38, 49, 73, 74, 81, 84, 98, 140, 146, 148, 152, 162, 200], (.killOne 4 56 false))
def certSep50 : List ℕ × Cert112 := ([11, 25, 38, 41, 49, 69, 74, 76, 82, 100, 145, 146, 148, 162, 164, 200], (.killOne 0 7 false))
def certSep51 : List ℕ × Cert112 := ([11, 25, 37, 42, 49, 70, 73, 84, 84, 98, 140, 145, 146, 164, 168, 194], (.killOne 0 7 false))
def certSep52 : List ℕ × Cert112 := ([11, 26, 37, 37, 44, 73, 73, 82, 82, 104, 134, 148, 148, 161, 176, 194], (.pairElim 0 2 true 0 3 false (.pairElim 0 3 true 0 3 false (.pairElim 0 4 true 0 12 false (.pairElim 0 5 true 0 3 false (.pairElim 0 6 true 0 3 false (.pairElim 0 6 false 1 130 false .leaf)))))))
def certSep53 : List ℕ × Cert112 := ([11, 37, 37, 42, 50, 70, 73, 73, 82, 84, 145, 148, 152, 162, 168, 196], (.pairElim 0 1 true 0 3 false (.pairElim 0 2 true 0 3 false (.pairElim 0 4 false 2 112 false (.pairElim 0 6 true 0 3 false (.pairElim 0 7 true 0 3 false (.pairElim 0 7 false 1 18 false .leaf)))))))
def certSep54 : List ℕ × Cert112 := ([11, 37, 37, 41, 50, 73, 74, 76, 82, 82, 145, 148, 148, 162, 168, 196], (.killOne 0 7 false))
def certSep55 : List ℕ × Cert112 := ([11, 37, 37, 50, 73, 73, 74, 82, 84, 100, 140, 145, 146, 148, 162, 168], (.killOne 0 7 false))
def certSep56 : List ℕ × Cert112 := ([19, 21, 37, 38, 49, 73, 74, 76, 82, 100, 137, 146, 152, 162, 168, 196], (.pairElim 0 1 true 0 3 false (.pairElim 0 2 true 0 3 false (.pairElim 0 3 true 0 3 false (.pairElim 0 4 true 0 3 false (.pairElim 0 8 true 0 3 false (.pairElim 0 11 true 0 3 false (.pairElim 0 13 true 0 3 false (.pairElim 0 13 false 1 8 false .leaf)))))))))
def certSep57 : List ℕ × Cert112 := ([11, 37, 41, 49, 69, 73, 74, 82, 84, 98, 140, 146, 148, 152, 162, 164], (.killOne 0 7 false))
def certSep58 : List ℕ × Cert112 := ([11, 37, 38, 49, 73, 73, 74, 84, 84, 98, 140, 145, 146, 152, 162, 164], (.killOne 0 7 false))
def certSep59 : List ℕ × Cert112 := ([11, 38, 41, 41, 50, 69, 69, 82, 82, 100, 138, 145, 148, 152, 164, 200], (.killOne 13 28 false))
def certSep60 : List ℕ × Cert112 := ([19, 21, 38, 41, 42, 73, 76, 81, 82, 98, 137, 146, 152, 164, 164, 196], (.pairElim 0 6 false 1 131 false (.pairElim 0 7 true 0 3 false (.pairElim 0 8 true 0 3 false (.pairElim 0 11 true 0 3 false (.pairElim 0 12 false 1 7 false (.pairElim 6 9 false 1 28 false (.pairElim 9 12 false 2 28 false (.pairElim 0 4 true 1 14 false (.pairElim 0 9 true 0 0 true (.pairElim 0 9 false 1 5 false .leaf)))))))))))
def certSep61 : List ℕ × Cert112 := ([19, 21, 37, 41, 50, 73, 74, 81, 82, 100, 138, 140, 152, 162, 164, 196], (.pairElim 0 1 true 0 3 false (.pairElim 0 2 true 0 3 false (.pairElim 0 4 true 0 3 false (.pairElim 0 7 true 0 3 false (.pairElim 0 8 true 0 3 false (.pairElim 0 9 false 1 129 false (.pairElim 0 13 true 0 3 false (.pairElim 0 14 false 1 8 false (.pairElim 0 15 false 1 8 false (.pairElim 2 9 true 0 96 false (.pairElim 4 9 true 0 48 false (.pairElim 7 9 true 0 96 false (.pairElim 8 9 true 0 96 false (.pairElim 9 13 true 0 96 false (.pairElim 9 14 true 0 0 true (.pairElim 9 15 true 0 0 true (.pairElim 9 15 false 1 8 false .leaf))))))))))))))))))
def certSep62 : List ℕ × Cert112 := ([19, 25, 37, 37, 38, 73, 73, 82, 82, 98, 138, 148, 148, 168, 168, 196], (.killOne 0 131 false))

def fullCertTree : BTree (List ℕ × Cert112) :=
  (.node (.node (.node (.node (.node (.node certTree00 certSep05 certTree01) certSep04 (.node certTree02 certSep06 certTree03)) certSep03 (.node (.node certTree04 certSep08 certTree05) certSep07 (.node certTree06 certSep09 certTree07))) certSep02 (.node (.node (.node certTree08 certSep12 certTree09) certSep11 (.node certTree10 certSep13 certTree11)) certSep10 (.node (.node certTree12 certSep15 certTree13) certSep14 (.node certTree14 certSep16 certTree15)))) certSep01 (.node (.node (.node (.node certTree16 certSep20 certTree17) certSep19 (.node certTree18 certSep21 certTree19)) certSep18 (.node (.node certTree20 certSep23 certTree21) certSep22 (.node certTree22 certSep24 certTree23))) certSep17 (.node (.node (.node certTree24 certSep27 certTree25) certSep26 (.node certTree26 certSep28 certTree27)) certSep25 (.node (.node certTree28 certSep30 certTree29) certSep29 (.node certTree30 certSep31 certTree31))))) certSep00 (.node (.node (.node (.node (.node certTree32 certSep36 certTree33) certSep35 (.node certTree34 certSep37 certTree35)) certSep34 (.node (.node certTree36 certSep39 certTree37) certSep38 (.node certTree38 certSep40 certTree39))) certSep33 (.node (.node (.node certTree40 certSep43 certTree41) certSep42 (.node certTree42 certSep44 certTree43)) certSep41 (.node (.node certTree44 certSep46 certTree45) certSep45 (.node certTree46 certSep47 certTree47)))) certSep32 (.node (.node (.node (.node certTree48 certSep51 certTree49) certSep50 (.node certTree50 certSep52 certTree51)) certSep49 (.node (.node certTree52 certSep54 certTree53) certSep53 (.node certTree54 certSep55 certTree55))) certSep48 (.node (.node (.node certTree56 certSep58 certTree57) certSep57 (.node certTree58 certSep59 certTree59)) certSep56 (.node (.node certTree60 certSep61 certTree61) certSep60 (.node certTree62 certSep62 certTree63))))))

def masks112 : List (List ℕ) :=
  fullCertTree.toList.map Prod.fst

theorem certSep00_ok : certCheckFn certSep00 = true := by decide +kernel
theorem certSep01_ok : certCheckFn certSep01 = true := by decide +kernel
theorem certSep02_ok : certCheckFn certSep02 = true := by decide +kernel
theorem certSep03_ok : certCheckFn certSep03 = true := by decide +kernel
theorem certSep04_ok : certCheckFn certSep04 = true := by decide +kernel
theorem certSep05_ok : certCheckFn certSep05 = true := by decide +kernel
theorem certSep06_ok : certCheckFn certSep06 = true := by decide +kernel
theorem certSep07_ok : certCheckFn certSep07 = true := by decide +kernel
theorem certSep08_ok : certCheckFn certSep08 = true := by decide +kernel
theorem certSep09_ok : certCheckFn certSep09 = true := by decide +kernel
theorem certSep10_ok : certCheckFn certSep10 = true := by decide +kernel
theorem certSep11_ok : certCheckFn certSep11 = true := by decide +kernel
theorem certSep12_ok : certCheckFn certSep12 = true := by decide +kernel
theorem certSep13_ok : certCheckFn certSep13 = true := by decide +kernel
theorem certSep14_ok : certCheckFn certSep14 = true := by decide +kernel
theorem certSep15_ok : certCheckFn certSep15 = true := by decide +kernel
theorem certSep16_ok : certCheckFn certSep16 = true := by decide +kernel
theorem certSep17_ok : certCheckFn certSep17 = true := by decide +kernel
theorem certSep18_ok : certCheckFn certSep18 = true := by decide +kernel
theorem certSep19_ok : certCheckFn certSep19 = true := by decide +kernel
theorem certSep20_ok : certCheckFn certSep20 = true := by decide +kernel
theorem certSep21_ok : certCheckFn certSep21 = true := by decide +kernel
theorem certSep22_ok : certCheckFn certSep22 = true := by decide +kernel
theorem certSep23_ok : certCheckFn certSep23 = true := by decide +kernel
theorem certSep24_ok : certCheckFn certSep24 = true := by decide +kernel
theorem certSep25_ok : certCheckFn certSep25 = true := by decide +kernel
theorem certSep26_ok : certCheckFn certSep26 = true := by decide +kernel
theorem certSep27_ok : certCheckFn certSep27 = true := by decide +kernel
theorem certSep28_ok : certCheckFn certSep28 = true := by decide +kernel
theorem certSep29_ok : certCheckFn certSep29 = true := by decide +kernel
theorem certSep30_ok : certCheckFn certSep30 = true := by decide +kernel
theorem certSep31_ok : certCheckFn certSep31 = true := by decide +kernel
theorem certSep32_ok : certCheckFn certSep32 = true := by decide +kernel
theorem certSep33_ok : certCheckFn certSep33 = true := by decide +kernel
theorem certSep34_ok : certCheckFn certSep34 = true := by decide +kernel
theorem certSep35_ok : certCheckFn certSep35 = true := by decide +kernel
theorem certSep36_ok : certCheckFn certSep36 = true := by decide +kernel
theorem certSep37_ok : certCheckFn certSep37 = true := by decide +kernel
theorem certSep38_ok : certCheckFn certSep38 = true := by decide +kernel
theorem certSep39_ok : certCheckFn certSep39 = true := by decide +kernel
theorem certSep40_ok : certCheckFn certSep40 = true := by decide +kernel
theorem certSep41_ok : certCheckFn certSep41 = true := by decide +kernel
theorem certSep42_ok : certCheckFn certSep42 = true := by decide +kernel
theorem certSep43_ok : certCheckFn certSep43 = true := by decide +kernel
theorem certSep44_ok : certCheckFn certSep44 = true := by decide +kernel
theorem certSep45_ok : certCheckFn certSep45 = true := by decide +kernel
theorem certSep46_ok : certCheckFn certSep46 = true := by decide +kernel
theorem certSep47_ok : certCheckFn certSep47 = true := by decide +kernel
theorem certSep48_ok : certCheckFn certSep48 = true := by decide +kernel
theorem certSep49_ok : certCheckFn certSep49 = true := by decide +kernel
theorem certSep50_ok : certCheckFn certSep50 = true := by decide +kernel
theorem certSep51_ok : certCheckFn certSep51 = true := by decide +kernel
theorem certSep52_ok : certCheckFn certSep52 = true := by decide +kernel
theorem certSep53_ok : certCheckFn certSep53 = true := by decide +kernel
theorem certSep54_ok : certCheckFn certSep54 = true := by decide +kernel
theorem certSep55_ok : certCheckFn certSep55 = true := by decide +kernel
theorem certSep56_ok : certCheckFn certSep56 = true := by decide +kernel
theorem certSep57_ok : certCheckFn certSep57 = true := by decide +kernel
theorem certSep58_ok : certCheckFn certSep58 = true := by decide +kernel
theorem certSep59_ok : certCheckFn certSep59 = true := by decide +kernel
theorem certSep60_ok : certCheckFn certSep60 = true := by decide +kernel
theorem certSep61_ok : certCheckFn certSep61 = true := by decide +kernel
theorem certSep62_ok : certCheckFn certSep62 = true := by decide +kernel

theorem fullCertTree_ok : fullCertTree.all certCheckFn = true := by
  simp only [fullCertTree, BTree.all, certTree00_ok, certTree01_ok, certTree02_ok, certTree03_ok, certTree04_ok, certTree05_ok, certTree06_ok, certTree07_ok, certTree08_ok, certTree09_ok, certTree10_ok, certTree11_ok, certTree12_ok, certTree13_ok, certTree14_ok, certTree15_ok, certTree16_ok, certTree17_ok, certTree18_ok, certTree19_ok, certTree20_ok, certTree21_ok, certTree22_ok, certTree23_ok, certTree24_ok, certTree25_ok, certTree26_ok, certTree27_ok, certTree28_ok, certTree29_ok, certTree30_ok, certTree31_ok, certTree32_ok, certTree33_ok, certTree34_ok, certTree35_ok, certTree36_ok, certTree37_ok, certTree38_ok, certTree39_ok, certTree40_ok, certTree41_ok, certTree42_ok, certTree43_ok, certTree44_ok, certTree45_ok, certTree46_ok, certTree47_ok, certTree48_ok, certTree49_ok, certTree50_ok, certTree51_ok, certTree52_ok, certTree53_ok, certTree54_ok, certTree55_ok, certTree56_ok, certTree57_ok, certTree58_ok, certTree59_ok, certTree60_ok, certTree61_ok, certTree62_ok, certTree63_ok, certSep00_ok, certSep01_ok, certSep02_ok, certSep03_ok, certSep04_ok, certSep05_ok, certSep06_ok, certSep07_ok, certSep08_ok, certSep09_ok, certSep10_ok, certSep11_ok, certSep12_ok, certSep13_ok, certSep14_ok, certSep15_ok, certSep16_ok, certSep17_ok, certSep18_ok, certSep19_ok, certSep20_ok, certSep21_ok, certSep22_ok, certSep23_ok, certSep24_ok, certSep25_ok, certSep26_ok, certSep27_ok, certSep28_ok, certSep29_ok, certSep30_ok, certSep31_ok, certSep32_ok, certSep33_ok, certSep34_ok, certSep35_ok, certSep36_ok, certSep37_ok, certSep38_ok, certSep39_ok, certSep40_ok, certSep41_ok, certSep42_ok, certSep43_ok, certSep44_ok, certSep45_ok, certSep46_ok, certSep47_ok, certSep48_ok, certSep49_ok, certSep50_ok, certSep51_ok, certSep52_ok, certSep53_ok, certSep54_ok, certSep55_ok, certSep56_ok, certSep57_ok, certSep58_ok, certSep59_ok, certSep60_ok, certSep61_ok, certSep62_ok, Bool.and_true]

theorem stageC_ok :
    ∀ M ∈ masks112, ∃ c : Cert112, check112 (cfg112 M) (initState112 M) c = true :=
  cert_of_tree fullCertTree_ok

#print axioms stageC_ok
end LeapsInBounds.Proofs.OneLow112
