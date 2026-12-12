module

public import LeapsInBounds.Proofs.BookRamseyMaskReasons
public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk00
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk01
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk02
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk03
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk04
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk05
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk06
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk07
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk08
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk09
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk10
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk11
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk12
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk13
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk14
public import LeapsInBounds.Proofs.MaskCerts.D12Chunk15
@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

/- The membership disjunction below has one disjunct per canonical profile of
degree 12 (232), so the default `simp` recursion budget is too small for it.
This is a budget for the elaborator, not an extra assumption. -/
set_option maxRecDepth 40000

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection
open LeapsInBounds.Proofs.BookRamseyMaskReasons
open LeapsInBounds.Proofs.BookRamseyProfileTransport

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P1 P1 P1 P1 P1` of degree 12. -/
def csP12000 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P1 P1 P1 P2` of degree 12. -/
def csP12001 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P1 P1 P3` of degree 12. -/
def csP12002 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P1 P1 C3` of degree 12. -/
def csP12003 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P1 P2 P2` of degree 12. -/
def csP12004 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P1 P4` of degree 12. -/
def csP12005 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 4]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P1 C4` of degree 12. -/
def csP12006 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 4]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P2 P3` of degree 12. -/
def csP12007 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P2 C3` of degree 12. -/
def csP12008 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 3]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 P5` of degree 12. -/
def csP12009 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 5]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P1 C5` of degree 12. -/
def csP12010 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 5]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P2 P2 P2` of degree 12. -/
def csP12011 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P2 P4` of degree 12. -/
def csP12012 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 4]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P2 C4` of degree 12. -/
def csP12013 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 4]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P3 P3` of degree 12. -/
def csP12014 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 3]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P3 C3` of degree 12. -/
def csP12015 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 3]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 C3 C3` of degree 12. -/
def csP12016 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 3]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 P6` of degree 12. -/
def csP12017 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 6]

/-- The canonical profile `P1 P1 P1 P1 P1 P1 C6` of degree 12. -/
def csP12018 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 6]

/-- The canonical profile `P1 P1 P1 P1 P1 P2 P2 P3` of degree 12. -/
def csP12019 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 3]

/-- The canonical profile `P1 P1 P1 P1 P1 P2 P2 C3` of degree 12. -/
def csP12020 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 3]

/-- The canonical profile `P1 P1 P1 P1 P1 P2 P5` of degree 12. -/
def csP12021 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 5]

/-- The canonical profile `P1 P1 P1 P1 P1 P2 C5` of degree 12. -/
def csP12022 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 5]

/-- The canonical profile `P1 P1 P1 P1 P1 P3 P4` of degree 12. -/
def csP12023 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 4]

/-- The canonical profile `P1 P1 P1 P1 P1 P3 C4` of degree 12. -/
def csP12024 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 4]

/-- The canonical profile `P1 P1 P1 P1 P1 C3 P4` of degree 12. -/
def csP12025 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.path 4]

/-- The canonical profile `P1 P1 P1 P1 P1 C3 C4` of degree 12. -/
def csP12026 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 4]

/-- The canonical profile `P1 P1 P1 P1 P1 P7` of degree 12. -/
def csP12027 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 7]

/-- The canonical profile `P1 P1 P1 P1 P1 C7` of degree 12. -/
def csP12028 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 7]

/-- The canonical profile `P1 P1 P1 P1 P2 P2 P2 P2` of degree 12. -/
def csP12029 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2]

/-- The canonical profile `P1 P1 P1 P1 P2 P2 P4` of degree 12. -/
def csP12030 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 4]

/-- The canonical profile `P1 P1 P1 P1 P2 P2 C4` of degree 12. -/
def csP12031 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 4]

/-- The canonical profile `P1 P1 P1 P1 P2 P3 P3` of degree 12. -/
def csP12032 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3, Comp.path 3]

/-- The canonical profile `P1 P1 P1 P1 P2 P3 C3` of degree 12. -/
def csP12033 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3, Comp.cycle 3]

/-- The canonical profile `P1 P1 P1 P1 P2 C3 C3` of degree 12. -/
def csP12034 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.cycle 3]

/-- The canonical profile `P1 P1 P1 P1 P2 P6` of degree 12. -/
def csP12035 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 6]

/-- The canonical profile `P1 P1 P1 P1 P2 C6` of degree 12. -/
def csP12036 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 6]

/-- The canonical profile `P1 P1 P1 P1 P3 P5` of degree 12. -/
def csP12037 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 5]

/-- The canonical profile `P1 P1 P1 P1 P3 C5` of degree 12. -/
def csP12038 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 5]

/-- The canonical profile `P1 P1 P1 P1 C3 P5` of degree 12. -/
def csP12039 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.path 5]

/-- The canonical profile `P1 P1 P1 P1 C3 C5` of degree 12. -/
def csP12040 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 5]

/-- The canonical profile `P1 P1 P1 P1 P4 P4` of degree 12. -/
def csP12041 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 4, Comp.path 4]

/-- The canonical profile `P1 P1 P1 P1 P4 C4` of degree 12. -/
def csP12042 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 4, Comp.cycle 4]

/-- The canonical profile `P1 P1 P1 P1 C4 C4` of degree 12. -/
def csP12043 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 4, Comp.cycle 4]

/-- The canonical profile `P1 P1 P1 P1 P8` of degree 12. -/
def csP12044 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 8]

/-- The canonical profile `P1 P1 P1 P1 C8` of degree 12. -/
def csP12045 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 8]

/-- The canonical profile `P1 P1 P1 P2 P2 P2 P3` of degree 12. -/
def csP12046 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 3]

/-- The canonical profile `P1 P1 P1 P2 P2 P2 C3` of degree 12. -/
def csP12047 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.cycle 3]

/-- The canonical profile `P1 P1 P1 P2 P2 P5` of degree 12. -/
def csP12048 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 5]

/-- The canonical profile `P1 P1 P1 P2 P2 C5` of degree 12. -/
def csP12049 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 5]

/-- The canonical profile `P1 P1 P1 P2 P3 P4` of degree 12. -/
def csP12050 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3, Comp.path 4]

/-- The canonical profile `P1 P1 P1 P2 P3 C4` of degree 12. -/
def csP12051 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3, Comp.cycle 4]

/-- The canonical profile `P1 P1 P1 P2 C3 P4` of degree 12. -/
def csP12052 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.path 4]

/-- The canonical profile `P1 P1 P1 P2 C3 C4` of degree 12. -/
def csP12053 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.cycle 4]

/-- The canonical profile `P1 P1 P1 P2 P7` of degree 12. -/
def csP12054 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 7]

/-- The canonical profile `P1 P1 P1 P2 C7` of degree 12. -/
def csP12055 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 7]

/-- The canonical profile `P1 P1 P1 P3 P3 P3` of degree 12. -/
def csP12056 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 3, Comp.path 3]

/-- The canonical profile `P1 P1 P1 P3 P3 C3` of degree 12. -/
def csP12057 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 3, Comp.cycle 3]

/-- The canonical profile `P1 P1 P1 P3 C3 C3` of degree 12. -/
def csP12058 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 3, Comp.cycle 3]

/-- The canonical profile `P1 P1 P1 P3 P6` of degree 12. -/
def csP12059 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 6]

/-- The canonical profile `P1 P1 P1 P3 C6` of degree 12. -/
def csP12060 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 6]

/-- The canonical profile `P1 P1 P1 C3 C3 C3` of degree 12. -/
def csP12061 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 3, Comp.cycle 3]

/-- The canonical profile `P1 P1 P1 C3 P6` of degree 12. -/
def csP12062 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.path 6]

/-- The canonical profile `P1 P1 P1 C3 C6` of degree 12. -/
def csP12063 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 6]

/-- The canonical profile `P1 P1 P1 P4 P5` of degree 12. -/
def csP12064 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 4, Comp.path 5]

/-- The canonical profile `P1 P1 P1 P4 C5` of degree 12. -/
def csP12065 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 4, Comp.cycle 5]

/-- The canonical profile `P1 P1 P1 C4 P5` of degree 12. -/
def csP12066 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 4, Comp.path 5]

/-- The canonical profile `P1 P1 P1 C4 C5` of degree 12. -/
def csP12067 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 4, Comp.cycle 5]

/-- The canonical profile `P1 P1 P1 P9` of degree 12. -/
def csP12068 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.path 9]

/-- The canonical profile `P1 P1 P1 C9` of degree 12. -/
def csP12069 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 9]

/-- The canonical profile `P1 P1 P2 P2 P2 P2 P2` of degree 12. -/
def csP12070 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2]

/-- The canonical profile `P1 P1 P2 P2 P2 P4` of degree 12. -/
def csP12071 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 4]

/-- The canonical profile `P1 P1 P2 P2 P2 C4` of degree 12. -/
def csP12072 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 2, Comp.cycle 4]

/-- The canonical profile `P1 P1 P2 P2 P3 P3` of degree 12. -/
def csP12073 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 3, Comp.path 3]

/-- The canonical profile `P1 P1 P2 P2 P3 C3` of degree 12. -/
def csP12074 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 3, Comp.cycle 3]

/-- The canonical profile `P1 P1 P2 P2 C3 C3` of degree 12. -/
def csP12075 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 3, Comp.cycle 3]

/-- The canonical profile `P1 P1 P2 P2 P6` of degree 12. -/
def csP12076 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.path 6]

/-- The canonical profile `P1 P1 P2 P2 C6` of degree 12. -/
def csP12077 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 2, Comp.cycle 6]

/-- The canonical profile `P1 P1 P2 P3 P5` of degree 12. -/
def csP12078 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3, Comp.path 5]

/-- The canonical profile `P1 P1 P2 P3 C5` of degree 12. -/
def csP12079 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 3, Comp.cycle 5]

/-- The canonical profile `P1 P1 P2 C3 P5` of degree 12. -/
def csP12080 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.path 5]

/-- The canonical profile `P1 P1 P2 C3 C5` of degree 12. -/
def csP12081 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 3, Comp.cycle 5]

/-- The canonical profile `P1 P1 P2 P4 P4` of degree 12. -/
def csP12082 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 4, Comp.path 4]

/-- The canonical profile `P1 P1 P2 P4 C4` of degree 12. -/
def csP12083 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 4, Comp.cycle 4]

/-- The canonical profile `P1 P1 P2 C4 C4` of degree 12. -/
def csP12084 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 4, Comp.cycle 4]

/-- The canonical profile `P1 P1 P2 P8` of degree 12. -/
def csP12085 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.path 8]

/-- The canonical profile `P1 P1 P2 C8` of degree 12. -/
def csP12086 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 2, Comp.cycle 8]

/-- The canonical profile `P1 P1 P3 P3 P4` of degree 12. -/
def csP12087 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 3, Comp.path 4]

/-- The canonical profile `P1 P1 P3 P3 C4` of degree 12. -/
def csP12088 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 3, Comp.cycle 4]

/-- The canonical profile `P1 P1 P3 C3 P4` of degree 12. -/
def csP12089 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 3, Comp.path 4]

/-- The canonical profile `P1 P1 P3 C3 C4` of degree 12. -/
def csP12090 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 3, Comp.cycle 4]

/-- The canonical profile `P1 P1 P3 P7` of degree 12. -/
def csP12091 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 3, Comp.path 7]

/-- The canonical profile `P1 P1 P3 C7` of degree 12. -/
def csP12092 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 3, Comp.cycle 7]

/-- The canonical profile `P1 P1 C3 C3 P4` of degree 12. -/
def csP12093 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 3, Comp.path 4]

/-- The canonical profile `P1 P1 C3 C3 C4` of degree 12. -/
def csP12094 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 3, Comp.cycle 4]

/-- The canonical profile `P1 P1 C3 P7` of degree 12. -/
def csP12095 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.path 7]

/-- The canonical profile `P1 P1 C3 C7` of degree 12. -/
def csP12096 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 3, Comp.cycle 7]

/-- The canonical profile `P1 P1 P4 P6` of degree 12. -/
def csP12097 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 4, Comp.path 6]

/-- The canonical profile `P1 P1 P4 C6` of degree 12. -/
def csP12098 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 4, Comp.cycle 6]

/-- The canonical profile `P1 P1 C4 P6` of degree 12. -/
def csP12099 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 4, Comp.path 6]

/-- The canonical profile `P1 P1 C4 C6` of degree 12. -/
def csP12100 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 4, Comp.cycle 6]

/-- The canonical profile `P1 P1 P5 P5` of degree 12. -/
def csP12101 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 5, Comp.path 5]

/-- The canonical profile `P1 P1 P5 C5` of degree 12. -/
def csP12102 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 5, Comp.cycle 5]

/-- The canonical profile `P1 P1 C5 C5` of degree 12. -/
def csP12103 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 5, Comp.cycle 5]

/-- The canonical profile `P1 P1 P10` of degree 12. -/
def csP12104 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 10]

/-- The canonical profile `P1 P1 C10` of degree 12. -/
def csP12105 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 10]

/-- The canonical profile `C3 C3 C3 C3` of degree 12. -/
def csP12206 : List Comp := [Comp.cycle 3, Comp.cycle 3, Comp.cycle 3, Comp.cycle 3]

/-- **Every canonical profile of degree 12 is excluded.** -/
theorem certTwelve (cs : List Comp) (hcs : cs ∈ profiles 12) :
    InternalExcludedCanon 12 cs ∨ HandExcludedCanon 12 cs ∨ CanonicalSeparating 12 cs (12 : ℕ) := by
  have htrue : profiles 12 = [csP12000, csP12001, csP12002, csP12003, csP12004, csP12005, csP12006, csP12007, csP12008, csP12009, csP12010, csP12011, csP12012, csP12013, csP12014, csP12015, csP12016, csP12017, csP12018, csP12019, csP12020, csP12021, csP12022, csP12023, csP12024, csP12025, csP12026, csP12027, csP12028, csP12029, csP12030, csP12031, csP12032, csP12033, csP12034, csP12035, csP12036, csP12037, csP12038, csP12039, csP12040, csP12041, csP12042, csP12043, csP12044, csP12045, csP12046, csP12047, csP12048, csP12049, csP12050, csP12051, csP12052, csP12053, csP12054, csP12055, csP12056, csP12057, csP12058, csP12059, csP12060, csP12061, csP12062, csP12063, csP12064, csP12065, csP12066, csP12067, csP12068, csP12069, csP12070, csP12071, csP12072, csP12073, csP12074, csP12075, csP12076, csP12077, csP12078, csP12079, csP12080, csP12081, csP12082, csP12083, csP12084, csP12085, csP12086, csP12087, csP12088, csP12089, csP12090, csP12091, csP12092, csP12093, csP12094, csP12095, csP12096, csP12097, csP12098, csP12099, csP12100, csP12101, csP12102, csP12103, csP12104, csP12105, csP12106, csP12107, csP12108, csP12109, csP12110, csP12111, csP12112, csP12113, csP12114, csP12115, csP12116, csP12117, csP12118, csP12119, csP12120, csP12121, csP12122, csP12123, csP12124, csP12125, csP12126, csP12127, csP12128, csP12129, csP12130, csP12131, csP12132, csP12133, csP12134, csP12135, csP12136, csP12137, csP12138, csP12139, csP12140, csP12141, csP12142, csP12143, csP12144, csP12145, csP12146, csP12147, csP12148, csP12149, csP12150, csP12151, csP12152, csP12153, csP12154, csP12155, csP12156, csP12157, csP12158, csP12159, csP12160, csP12161, csP12162, csP12163, csP12164, csP12165, csP12166, csP12167, csP12168, csP12169, csP12170, csP12171, csP12172, csP12173, csP12174, csP12175, csP12176, csP12177, csP12178, csP12179, csP12180, csP12181, csP12182, csP12183, csP12184, csP12185, csP12186, csP12187, csP12188, csP12189, csP12190, csP12191, csP12192, csP12193, csP12194, csP12195, csP12196, csP12197, csP12198, csP12199, csP12200, csP12201, csP12202, csP12203, csP12204, csP12205, csP12206, csP12207, csP12208, csP12209, csP12210, csP12211, csP12212, csP12213, csP12214, csP12215, csP12216, csP12217, csP12218, csP12219, csP12220, csP12221, csP12222, csP12223, csP12224, csP12225, csP12226, csP12227, csP12228, csP12229, csP12230, csP12231] := by decide

  have hsub : ∀ cs' ∈ profiles 12, cs' ∈ [csP12000, csP12001, csP12002, csP12003, csP12004, csP12005, csP12006, csP12007, csP12008, csP12009, csP12010, csP12011, csP12012, csP12013, csP12014, csP12015, csP12016, csP12017, csP12018, csP12019, csP12020, csP12021, csP12022, csP12023, csP12024, csP12025, csP12026, csP12027, csP12028, csP12029, csP12030, csP12031, csP12032, csP12033, csP12034, csP12035, csP12036, csP12037, csP12038, csP12039, csP12040, csP12041, csP12042, csP12043, csP12044, csP12045, csP12046, csP12047, csP12048, csP12049, csP12050, csP12051, csP12052, csP12053, csP12054, csP12055, csP12056, csP12057, csP12058, csP12059, csP12060, csP12061, csP12062, csP12063, csP12064, csP12065, csP12066, csP12067, csP12068, csP12069, csP12070, csP12071, csP12072, csP12073, csP12074, csP12075, csP12076, csP12077, csP12078, csP12079, csP12080, csP12081, csP12082, csP12083, csP12084, csP12085, csP12086, csP12087, csP12088, csP12089, csP12090, csP12091, csP12092, csP12093, csP12094, csP12095, csP12096, csP12097, csP12098, csP12099, csP12100, csP12101, csP12102, csP12103, csP12104, csP12105, csP12106, csP12107, csP12108, csP12109, csP12110, csP12111, csP12112, csP12113, csP12114, csP12115, csP12116, csP12117, csP12118, csP12119, csP12120, csP12121, csP12122, csP12123, csP12124, csP12125, csP12126, csP12127, csP12128, csP12129, csP12130, csP12131, csP12132, csP12133, csP12134, csP12135, csP12136, csP12137, csP12138, csP12139, csP12140, csP12141, csP12142, csP12143, csP12144, csP12145, csP12146, csP12147, csP12148, csP12149, csP12150, csP12151, csP12152, csP12153, csP12154, csP12155, csP12156, csP12157, csP12158, csP12159, csP12160, csP12161, csP12162, csP12163, csP12164, csP12165, csP12166, csP12167, csP12168, csP12169, csP12170, csP12171, csP12172, csP12173, csP12174, csP12175, csP12176, csP12177, csP12178, csP12179, csP12180, csP12181, csP12182, csP12183, csP12184, csP12185, csP12186, csP12187, csP12188, csP12189, csP12190, csP12191, csP12192, csP12193, csP12194, csP12195, csP12196, csP12197, csP12198, csP12199, csP12200, csP12201, csP12202, csP12203, csP12204, csP12205, csP12206, csP12207, csP12208, csP12209, csP12210, csP12211, csP12212, csP12213, csP12214, csP12215, csP12216, csP12217, csP12218, csP12219, csP12220, csP12221, csP12222, csP12223, csP12224, csP12225, csP12226, csP12227, csP12228, csP12229, csP12230, csP12231] := by

    rw [htrue]

    decide
  have hmem : cs ∈ [csP12000, csP12001, csP12002, csP12003, csP12004, csP12005, csP12006, csP12007, csP12008, csP12009, csP12010, csP12011, csP12012, csP12013, csP12014, csP12015, csP12016, csP12017, csP12018, csP12019, csP12020, csP12021, csP12022, csP12023, csP12024, csP12025, csP12026, csP12027, csP12028, csP12029, csP12030, csP12031, csP12032, csP12033, csP12034, csP12035, csP12036, csP12037, csP12038, csP12039, csP12040, csP12041, csP12042, csP12043, csP12044, csP12045, csP12046, csP12047, csP12048, csP12049, csP12050, csP12051, csP12052, csP12053, csP12054, csP12055, csP12056, csP12057, csP12058, csP12059, csP12060, csP12061, csP12062, csP12063, csP12064, csP12065, csP12066, csP12067, csP12068, csP12069, csP12070, csP12071, csP12072, csP12073, csP12074, csP12075, csP12076, csP12077, csP12078, csP12079, csP12080, csP12081, csP12082, csP12083, csP12084, csP12085, csP12086, csP12087, csP12088, csP12089, csP12090, csP12091, csP12092, csP12093, csP12094, csP12095, csP12096, csP12097, csP12098, csP12099, csP12100, csP12101, csP12102, csP12103, csP12104, csP12105, csP12106, csP12107, csP12108, csP12109, csP12110, csP12111, csP12112, csP12113, csP12114, csP12115, csP12116, csP12117, csP12118, csP12119, csP12120, csP12121, csP12122, csP12123, csP12124, csP12125, csP12126, csP12127, csP12128, csP12129, csP12130, csP12131, csP12132, csP12133, csP12134, csP12135, csP12136, csP12137, csP12138, csP12139, csP12140, csP12141, csP12142, csP12143, csP12144, csP12145, csP12146, csP12147, csP12148, csP12149, csP12150, csP12151, csP12152, csP12153, csP12154, csP12155, csP12156, csP12157, csP12158, csP12159, csP12160, csP12161, csP12162, csP12163, csP12164, csP12165, csP12166, csP12167, csP12168, csP12169, csP12170, csP12171, csP12172, csP12173, csP12174, csP12175, csP12176, csP12177, csP12178, csP12179, csP12180, csP12181, csP12182, csP12183, csP12184, csP12185, csP12186, csP12187, csP12188, csP12189, csP12190, csP12191, csP12192, csP12193, csP12194, csP12195, csP12196, csP12197, csP12198, csP12199, csP12200, csP12201, csP12202, csP12203, csP12204, csP12205, csP12206, csP12207, csP12208, csP12209, csP12210, csP12211, csP12212, csP12213, csP12214, csP12215, csP12216, csP12217, csP12218, csP12219, csP12220, csP12221, csP12222, csP12223, csP12224, csP12225, csP12226, csP12227, csP12228, csP12229, csP12230, csP12231] := hsub cs hcs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inl (internalExcludedCanon_of_internalB (by decide))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12106 certP12106))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12107 certP12107))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12108 certP12108))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12109 certP12109))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12110 certP12110))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12111 certP12111))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12112 certP12112))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12113 certP12113))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12114 certP12114))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12115 certP12115))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12116 certP12116))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12117 certP12117))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12118 certP12118))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12119 certP12119))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12120 certP12120))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12121 certP12121))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12122 certP12122))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12123 certP12123))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12124 certP12124))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12125 certP12125))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12126 certP12126))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12127 certP12127))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12128 certP12128))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12129 certP12129))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12130 certP12130))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12131 certP12131))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12132 certP12132))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12133 certP12133))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12134 certP12134))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12135 certP12135))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12136 certP12136))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12137 certP12137))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12138 certP12138))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12139 certP12139))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12140 certP12140))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12141 certP12141))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12142 certP12142))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12143 certP12143))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12144 certP12144))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12145 certP12145))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12146 certP12146))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12147 certP12147))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12148 certP12148))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12149 certP12149))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12150 certP12150))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12151 certP12151))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12152 certP12152))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12153 certP12153))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12154 certP12154))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12155 certP12155))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12156 certP12156))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12157 certP12157))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12158 certP12158))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12159 certP12159))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12160 certP12160))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12161 certP12161))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12162 certP12162))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12163 certP12163))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12164 certP12164))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12165 certP12165))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12166 certP12166))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12167 certP12167))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12168 certP12168))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12169 certP12169))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12170 certP12170))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12171 certP12171))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12172 certP12172))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12173 certP12173))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12174 certP12174))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12175 certP12175))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12176 certP12176))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12177 certP12177))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12178 certP12178))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12179 certP12179))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12180 certP12180))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12181 certP12181))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12182 certP12182))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12183 certP12183))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12184 certP12184))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12185 certP12185))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12186 certP12186))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12187 certP12187))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12188 certP12188))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12189 certP12189))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12190 certP12190))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12191 certP12191))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12192 certP12192))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12193 certP12193))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12194 certP12194))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12195 certP12195))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12196 certP12196))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12197 certP12197))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12198 certP12198))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12199 certP12199))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12200 certP12200))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12201 certP12201))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12202 certP12202))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12203 certP12203))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12204 certP12204))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12205 certP12205))
  · exact Or.inr (Or.inl (by unfold HandExcludedCanon; decide))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12207 certP12207))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12208 certP12208))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12209 certP12209))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12210 certP12210))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12211 certP12211))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12212 certP12212))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12213 certP12213))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12214 certP12214))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12215 certP12215))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12216 certP12216))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12217 certP12217))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12218 certP12218))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12219 certP12219))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12220 certP12220))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12221 certP12221))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12222 certP12222))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12223 certP12223))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12224 certP12224))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12225 certP12225))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12226 certP12226))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12227 certP12227))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12228 certP12228))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12229 certP12229))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12230 certP12230))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP12231 certP12231))

end LeapsInBounds.Proofs.MaskCerts
