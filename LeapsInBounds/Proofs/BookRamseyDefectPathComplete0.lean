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

theorem complete0 (hlp : ClosedFull a twelve[0] survivor0Full)
    (hr : Reduced a b twelve[0]) {z : List ℕ} (hz : z ∈ survivor0Rows)
    (hf : ∀ i, Represents b i (z.getD i.val 0)) : False := by
  obtain ⟨i,hi,hz⟩ := List.mem_iff_getElem.mp hz
  subst z
  have hs : ∃ c, checkFinish twelve[0] survivor0Full
      (fun j => (survivor0Rows.getD i []).getD j.val 0) c = true := by
    change i < 104 at hi
    interval_cases i
    · exact replay0_0
    · exact replay0_1
    · exact replay0_2
    · exact replay0_3
    · exact replay0_4
    · exact replay0_5
    · exact replay0_6
    · exact replay0_7
    · exact replay0_8
    · exact replay0_9
    · exact replay0_10
    · exact replay0_11
    · exact replay0_12
    · exact replay0_13
    · exact replay0_14
    · exact replay0_15
    · exact replay0_16
    · exact replay0_17
    · exact replay0_18
    · exact replay0_19
    · exact replay0_20
    · exact replay0_21
    · exact replay0_22
    · exact replay0_23
    · exact replay0_24
    · exact replay0_25
    · exact replay0_26
    · exact replay0_27
    · exact replay0_28
    · exact replay0_29
    · exact replay0_30
    · exact replay0_31
    · exact replay0_32
    · exact replay0_33
    · exact replay0_34
    · exact replay0_35
    · exact replay0_36
    · exact replay0_37
    · exact replay0_38
    · exact replay0_39
    · exact replay0_40
    · exact replay0_41
    · exact replay0_42
    · exact replay0_43
    · exact replay0_44
    · exact replay0_45
    · exact replay0_46
    · exact replay0_47
    · exact replay0_48
    · exact replay0_49
    · exact replay0_50
    · exact replay0_51
    · exact replay0_52
    · exact replay0_53
    · exact replay0_54
    · exact replay0_55
    · exact replay0_56
    · exact replay0_57
    · exact replay0_58
    · exact replay0_59
    · exact replay0_60
    · exact replay0_61
    · exact replay0_62
    · exact replay0_63
    · exact replay0_64
    · exact replay0_65
    · exact replay0_66
    · exact replay0_67
    · exact replay0_68
    · exact replay0_69
    · exact replay0_70
    · exact replay0_71
    · exact replay0_72
    · exact replay0_73
    · exact replay0_74
    · exact replay0_75
    · exact replay0_76
    · exact replay0_77
    · exact replay0_78
    · exact replay0_79
    · exact replay0_80
    · exact replay0_81
    · exact replay0_82
    · exact replay0_83
    · exact replay0_84
    · exact replay0_85
    · exact replay0_86
    · exact replay0_87
    · exact replay0_88
    · exact replay0_89
    · exact replay0_90
    · exact replay0_91
    · exact replay0_92
    · exact replay0_93
    · exact replay0_94
    · exact replay0_95
    · exact replay0_96
    · exact replay0_97
    · exact replay0_98
    · exact replay0_99
    · exact replay0_100
    · exact replay0_101
    · exact replay0_102
    · exact replay0_103
  obtain ⟨c,hs⟩ := hs
  rw [show survivor0Rows.getD i [] = survivor0Rows[i] by simp [List.getD,hi]] at hs
  exact checkFinish_sound hlp hr (by decide +kernel) hf hs

#print axioms complete0
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.PathPair.Project
