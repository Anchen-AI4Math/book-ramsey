module
public import LeapsInBounds.Proofs.BookRamseyDefectPathReplay01A
public import LeapsInBounds.Proofs.BookRamseyDefectPathReplay01B
public import LeapsInBounds.Proofs.BookRamseyDefectPathReplay01C
public import LeapsInBounds.Proofs.BookRamseyDefectPathReplay01D

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project

open LeapsInBounds.Proofs.BookRamseyMaxNine
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyDefectCommutator

set_option maxHeartbeats 50000000
set_option maxRecDepth 16384

local instance : NeZero p.n := ⟨by decide⟩

variable {A : Fin 25 → Fin 25 → ℤ}
  {a : I ≃ {u // u ∈ lowVertices A}}
  {b : V ≃ {u // u ∈ Finset.univ \ lowVertices A}}

theorem complete1 (hlp : ClosedFull a twelve[1] survivor1Full)
    (hr : Reduced a b twelve[1]) {z : List ℕ} (hz : z ∈ survivor1Rows)
    (hf : ∀ i, Represents b i (z.getD i.val 0)) : False := by
  obtain ⟨i,hi,hz⟩ := List.mem_iff_getElem.mp hz
  subst z
  have hs : ∃ c, checkFinish twelve[1] survivor1Full
      (fun j => (survivor1Rows.getD i []).getD j.val 0) c = true := by
    change i < 104 at hi
    interval_cases i
    · exact replay1_0
    · exact replay1_1
    · exact replay1_2
    · exact replay1_3
    · exact replay1_4
    · exact replay1_5
    · exact replay1_6
    · exact replay1_7
    · exact replay1_8
    · exact replay1_9
    · exact replay1_10
    · exact replay1_11
    · exact replay1_12
    · exact replay1_13
    · exact replay1_14
    · exact replay1_15
    · exact replay1_16
    · exact replay1_17
    · exact replay1_18
    · exact replay1_19
    · exact replay1_20
    · exact replay1_21
    · exact replay1_22
    · exact replay1_23
    · exact replay1_24
    · exact replay1_25
    · exact replay1_26
    · exact replay1_27
    · exact replay1_28
    · exact replay1_29
    · exact replay1_30
    · exact replay1_31
    · exact replay1_32
    · exact replay1_33
    · exact replay1_34
    · exact replay1_35
    · exact replay1_36
    · exact replay1_37
    · exact replay1_38
    · exact replay1_39
    · exact replay1_40
    · exact replay1_41
    · exact replay1_42
    · exact replay1_43
    · exact replay1_44
    · exact replay1_45
    · exact replay1_46
    · exact replay1_47
    · exact replay1_48
    · exact replay1_49
    · exact replay1_50
    · exact replay1_51
    · exact replay1_52
    · exact replay1_53
    · exact replay1_54
    · exact replay1_55
    · exact replay1_56
    · exact replay1_57
    · exact replay1_58
    · exact replay1_59
    · exact replay1_60
    · exact replay1_61
    · exact replay1_62
    · exact replay1_63
    · exact replay1_64
    · exact replay1_65
    · exact replay1_66
    · exact replay1_67
    · exact replay1_68
    · exact replay1_69
    · exact replay1_70
    · exact replay1_71
    · exact replay1_72
    · exact replay1_73
    · exact replay1_74
    · exact replay1_75
    · exact replay1_76
    · exact replay1_77
    · exact replay1_78
    · exact replay1_79
    · exact replay1_80
    · exact replay1_81
    · exact replay1_82
    · exact replay1_83
    · exact replay1_84
    · exact replay1_85
    · exact replay1_86
    · exact replay1_87
    · exact replay1_88
    · exact replay1_89
    · exact replay1_90
    · exact replay1_91
    · exact replay1_92
    · exact replay1_93
    · exact replay1_94
    · exact replay1_95
    · exact replay1_96
    · exact replay1_97
    · exact replay1_98
    · exact replay1_99
    · exact replay1_100
    · exact replay1_101
    · exact replay1_102
    · exact replay1_103
  obtain ⟨c,hs⟩ := hs
  rw [show survivor1Rows.getD i [] = survivor1Rows[i] by simp [List.getD,hi]] at hs
  exact checkFinish_sound hlp hr (by decide +kernel) hf hs

#print axioms complete1
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
