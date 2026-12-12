module
public import LeapsInBounds.Proofs.OneLow112.IndexFirst
public import LeapsInBounds.Proofs.OneLow112.CertsAll
@[expose] public section
namespace LeapsInBounds.Proofs.OneLow112.Packed
open LeapsInBounds.Proofs.BookRamseyOneLow112
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem project_node {a b : BTree (List ℕ)} {l r : BTree (List ℕ × Cert112)}
    {v : List ℕ} {x : List ℕ × Cert112} (hl : a = project l)
    (hv : v = x.1) (hr : b = project r) :
    BTree.node a v b = project (.node l x r) := by
  rw [hl,hv,hr]
  rfl

theorem block01_project : block01 = project certTree01 := by rfl
theorem block02_project : block02 = project certTree02 := by rfl
theorem block03_project : block03 = project certTree03 := by rfl
theorem block04_project : block04 = project certTree04 := by rfl
theorem block05_project : block05 = project certTree05 := by rfl
theorem block06_project : block06 = project certTree06 := by rfl
theorem block07_project : block07 = project certTree07 := by rfl
theorem block08_project : block08 = project certTree08 := by rfl
theorem block09_project : block09 = project certTree09 := by rfl
theorem block10_project : block10 = project certTree10 := by rfl
theorem block11_project : block11 = project certTree11 := by rfl
theorem block12_project : block12 = project certTree12 := by rfl
theorem block13_project : block13 = project certTree13 := by rfl
theorem block14_project : block14 = project certTree14 := by rfl
theorem block15_project : block15 = project certTree15 := by rfl
theorem block16_project : block16 = project certTree16 := by rfl
theorem block17_project : block17 = project certTree17 := by rfl
theorem block18_project : block18 = project certTree18 := by rfl
theorem block19_project : block19 = project certTree19 := by rfl
theorem block20_project : block20 = project certTree20 := by rfl
theorem block21_project : block21 = project certTree21 := by rfl
theorem block22_project : block22 = project certTree22 := by rfl
theorem block23_project : block23 = project certTree23 := by rfl
theorem block24_project : block24 = project certTree24 := by rfl
theorem block25_project : block25 = project certTree25 := by rfl
theorem block26_project : block26 = project certTree26 := by rfl
theorem block27_project : block27 = project certTree27 := by rfl
theorem block28_project : block28 = project certTree28 := by rfl
theorem block29_project : block29 = project certTree29 := by rfl
theorem block30_project : block30 = project certTree30 := by rfl
theorem block31_project : block31 = project certTree31 := by rfl
theorem block32_project : block32 = project certTree32 := by rfl
theorem block33_project : block33 = project certTree33 := by rfl
theorem block34_project : block34 = project certTree34 := by rfl
theorem block35_project : block35 = project certTree35 := by rfl
theorem block36_project : block36 = project certTree36 := by rfl
theorem block37_project : block37 = project certTree37 := by rfl
theorem block38_project : block38 = project certTree38 := by rfl
theorem block39_project : block39 = project certTree39 := by rfl
theorem block40_project : block40 = project certTree40 := by rfl
theorem block41_project : block41 = project certTree41 := by rfl
theorem block42_project : block42 = project certTree42 := by rfl
theorem block43_project : block43 = project certTree43 := by rfl
theorem block44_project : block44 = project certTree44 := by rfl
theorem block45_project : block45 = project certTree45 := by rfl
theorem block46_project : block46 = project certTree46 := by rfl
theorem block47_project : block47 = project certTree47 := by rfl
theorem block48_project : block48 = project certTree48 := by rfl
theorem block49_project : block49 = project certTree49 := by rfl
theorem block50_project : block50 = project certTree50 := by rfl
theorem block51_project : block51 = project certTree51 := by rfl
theorem block52_project : block52 = project certTree52 := by rfl
theorem block53_project : block53 = project certTree53 := by rfl
theorem block54_project : block54 = project certTree54 := by rfl
theorem block55_project : block55 = project certTree55 := by rfl
theorem block56_project : block56 = project certTree56 := by rfl
theorem block57_project : block57 = project certTree57 := by rfl
theorem block58_project : block58 = project certTree58 := by rfl
theorem block59_project : block59 = project certTree59 := by rfl
theorem block60_project : block60 = project certTree60 := by rfl
theorem block61_project : block61 = project certTree61 := by rfl
theorem block62_project : block62 = project certTree62 := by rfl
theorem block63_project : block63 = project certTree63 := by rfl

theorem index_eq : index112 = project fullCertTree :=
  (project_node (v := pivot00) (x := certSep00) (project_node (v := pivot01) (x := certSep01) (project_node (v := pivot02) (x := certSep02) (project_node (v := pivot03) (x := certSep03) (project_node (v := pivot04) (x := certSep04) (project_node (v := pivot05) (x := certSep05) block00_project rfl block01_project) rfl (project_node (v := pivot06) (x := certSep06) block02_project rfl block03_project)) rfl (project_node (v := pivot07) (x := certSep07) (project_node (v := pivot08) (x := certSep08) block04_project rfl block05_project) rfl (project_node (v := pivot09) (x := certSep09) block06_project rfl block07_project))) rfl (project_node (v := pivot10) (x := certSep10) (project_node (v := pivot11) (x := certSep11) (project_node (v := pivot12) (x := certSep12) block08_project rfl block09_project) rfl (project_node (v := pivot13) (x := certSep13) block10_project rfl block11_project)) rfl (project_node (v := pivot14) (x := certSep14) (project_node (v := pivot15) (x := certSep15) block12_project rfl block13_project) rfl (project_node (v := pivot16) (x := certSep16) block14_project rfl block15_project)))) rfl (project_node (v := pivot17) (x := certSep17) (project_node (v := pivot18) (x := certSep18) (project_node (v := pivot19) (x := certSep19) (project_node (v := pivot20) (x := certSep20) block16_project rfl block17_project) rfl (project_node (v := pivot21) (x := certSep21) block18_project rfl block19_project)) rfl (project_node (v := pivot22) (x := certSep22) (project_node (v := pivot23) (x := certSep23) block20_project rfl block21_project) rfl (project_node (v := pivot24) (x := certSep24) block22_project rfl block23_project))) rfl (project_node (v := pivot25) (x := certSep25) (project_node (v := pivot26) (x := certSep26) (project_node (v := pivot27) (x := certSep27) block24_project rfl block25_project) rfl (project_node (v := pivot28) (x := certSep28) block26_project rfl block27_project)) rfl (project_node (v := pivot29) (x := certSep29) (project_node (v := pivot30) (x := certSep30) block28_project rfl block29_project) rfl (project_node (v := pivot31) (x := certSep31) block30_project rfl block31_project))))) rfl (project_node (v := pivot32) (x := certSep32) (project_node (v := pivot33) (x := certSep33) (project_node (v := pivot34) (x := certSep34) (project_node (v := pivot35) (x := certSep35) (project_node (v := pivot36) (x := certSep36) block32_project rfl block33_project) rfl (project_node (v := pivot37) (x := certSep37) block34_project rfl block35_project)) rfl (project_node (v := pivot38) (x := certSep38) (project_node (v := pivot39) (x := certSep39) block36_project rfl block37_project) rfl (project_node (v := pivot40) (x := certSep40) block38_project rfl block39_project))) rfl (project_node (v := pivot41) (x := certSep41) (project_node (v := pivot42) (x := certSep42) (project_node (v := pivot43) (x := certSep43) block40_project rfl block41_project) rfl (project_node (v := pivot44) (x := certSep44) block42_project rfl block43_project)) rfl (project_node (v := pivot45) (x := certSep45) (project_node (v := pivot46) (x := certSep46) block44_project rfl block45_project) rfl (project_node (v := pivot47) (x := certSep47) block46_project rfl block47_project)))) rfl (project_node (v := pivot48) (x := certSep48) (project_node (v := pivot49) (x := certSep49) (project_node (v := pivot50) (x := certSep50) (project_node (v := pivot51) (x := certSep51) block48_project rfl block49_project) rfl (project_node (v := pivot52) (x := certSep52) block50_project rfl block51_project)) rfl (project_node (v := pivot53) (x := certSep53) (project_node (v := pivot54) (x := certSep54) block52_project rfl block53_project) rfl (project_node (v := pivot55) (x := certSep55) block54_project rfl block55_project))) rfl (project_node (v := pivot56) (x := certSep56) (project_node (v := pivot57) (x := certSep57) (project_node (v := pivot58) (x := certSep58) block56_project rfl block57_project) rfl (project_node (v := pivot59) (x := certSep59) block58_project rfl block59_project)) rfl (project_node (v := pivot60) (x := certSep60) (project_node (v := pivot61) (x := certSep61) block60_project rfl block61_project) rfl (project_node (v := pivot62) (x := certSep62) block62_project rfl block63_project))))))

theorem global_checked {d : List ℕ} (h : Indexed d) (ms : List ℕ)
    (v : validDecomp112 d ms = true) :
    ∃ (s : Bool) (rot : Fin 8) (c : Cert112),
      let a := permMasks16 s rot.val ms
      check112 (cfg112 a) (initState112 a) c = true :=
  certify_from_global index_eq stageC_ok h ms v

#print axioms index_eq
#print axioms global_checked
end LeapsInBounds.Proofs.OneLow112.Packed
