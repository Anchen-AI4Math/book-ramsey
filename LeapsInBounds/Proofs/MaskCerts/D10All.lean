module

public import LeapsInBounds.Proofs.BookRamseyMaskReasons
public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import LeapsInBounds.Proofs.MaskCerts.D10Chunk00
public import LeapsInBounds.Proofs.MaskCerts.D10Chunk01
public import LeapsInBounds.Proofs.MaskCerts.D10Chunk02
public import LeapsInBounds.Proofs.MaskCerts.D10Chunk03
public import LeapsInBounds.Proofs.MaskCerts.D10Chunk04
public import LeapsInBounds.Proofs.MaskCerts.D10Chunk05
public import LeapsInBounds.Proofs.MaskCerts.D10Chunk06
@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

/- The membership disjunction below has one disjunct per canonical profile of
degree 10, so the default `simp` recursion budget is too small for it.
This is a budget for the elaborator, not an extra assumption. -/
set_option maxRecDepth 40000

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection
open LeapsInBounds.Proofs.BookRamseyMaskReasons
open LeapsInBounds.Proofs.BookRamseyProfileTransport

/-- The canonical profile `P1 P1 P1 C7` of degree 10. -/
def csP10028 : List Comp := [Comp.path 1, Comp.path 1, Comp.path 1, Comp.cycle 7]

/-- The canonical profile `P1 P1 C8` of degree 10. -/
def csP10045 : List Comp := [Comp.path 1, Comp.path 1, Comp.cycle 8]

/-- The canonical profile `P1 P2 C7` of degree 10. -/
def csP10055 : List Comp := [Comp.path 1, Comp.path 2, Comp.cycle 7]

/-- The canonical profile `P1 C9` of degree 10. -/
def csP10069 : List Comp := [Comp.path 1, Comp.cycle 9]

/-- The canonical profile `P2 P2 P2 P2 P2` of degree 10. -/
def csP10070 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 2]

/-- The canonical profile `P2 P2 P2 P4` of degree 10. -/
def csP10071 : List Comp := [Comp.path 2, Comp.path 2, Comp.path 2, Comp.path 4]

/-- The canonical profile `P2 C8` of degree 10. -/
def csP10086 : List Comp := [Comp.path 2, Comp.cycle 8]

/-- The canonical profile `C10` of degree 10. -/
def csP10105 : List Comp := [Comp.cycle 10]

private theorem certTen_cases (cs : List Comp) (hcs : cs ∈ profiles 10)
    (hopen : ∀ cs' ∈ [csP10028, csP10045, csP10055, csP10069, csP10070, csP10071, csP10086, csP10105],
      cs = cs' → InternalExcludedCanon 10 cs' ∨ HandExcludedCanon 10 cs' ∨ CanonicalSeparating 10 cs' (14 : ℕ)) :
    InternalExcludedCanon 10 cs ∨ HandExcludedCanon 10 cs ∨ CanonicalSeparating 10 cs (14 : ℕ) := by
  have hsub : ∀ cs' ∈ profiles 10, cs' ∈ [csP10000, csP10001, csP10002, csP10003, csP10004, csP10005, csP10006, csP10007, csP10008, csP10009, csP10010, csP10011, csP10012, csP10013, csP10014, csP10015, csP10016, csP10017, csP10018, csP10019, csP10020, csP10021, csP10022, csP10023, csP10024, csP10025, csP10026, csP10027, csP10028, csP10029, csP10030, csP10031, csP10032, csP10033, csP10034, csP10035, csP10036, csP10037, csP10038, csP10039, csP10040, csP10041, csP10042, csP10043, csP10044, csP10045, csP10046, csP10047, csP10048, csP10049, csP10050, csP10051, csP10052, csP10053, csP10054, csP10055, csP10056, csP10057, csP10058, csP10059, csP10060, csP10061, csP10062, csP10063, csP10064, csP10065, csP10066, csP10067, csP10068, csP10069, csP10070, csP10071, csP10072, csP10073, csP10074, csP10075, csP10076, csP10077, csP10078, csP10079, csP10080, csP10081, csP10082, csP10083, csP10084, csP10085, csP10086, csP10087, csP10088, csP10089, csP10090, csP10091, csP10092, csP10093, csP10094, csP10095, csP10096, csP10097, csP10098, csP10099, csP10100, csP10101, csP10102, csP10103, csP10104, csP10105] := by decide
  have hmem : cs ∈ [csP10000, csP10001, csP10002, csP10003, csP10004, csP10005, csP10006, csP10007, csP10008, csP10009, csP10010, csP10011, csP10012, csP10013, csP10014, csP10015, csP10016, csP10017, csP10018, csP10019, csP10020, csP10021, csP10022, csP10023, csP10024, csP10025, csP10026, csP10027, csP10028, csP10029, csP10030, csP10031, csP10032, csP10033, csP10034, csP10035, csP10036, csP10037, csP10038, csP10039, csP10040, csP10041, csP10042, csP10043, csP10044, csP10045, csP10046, csP10047, csP10048, csP10049, csP10050, csP10051, csP10052, csP10053, csP10054, csP10055, csP10056, csP10057, csP10058, csP10059, csP10060, csP10061, csP10062, csP10063, csP10064, csP10065, csP10066, csP10067, csP10068, csP10069, csP10070, csP10071, csP10072, csP10073, csP10074, csP10075, csP10076, csP10077, csP10078, csP10079, csP10080, csP10081, csP10082, csP10083, csP10084, csP10085, csP10086, csP10087, csP10088, csP10089, csP10090, csP10091, csP10092, csP10093, csP10094, csP10095, csP10096, csP10097, csP10098, csP10099, csP10100, csP10101, csP10102, csP10103, csP10104, csP10105] := hsub cs hcs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10000 certP10000))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10001 certP10001))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10002 certP10002))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10003 certP10003))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10004 certP10004))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10005 certP10005))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10006 certP10006))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10007 certP10007))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10008 certP10008))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10009 certP10009))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10010 certP10010))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10011 certP10011))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10012 certP10012))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10013 certP10013))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10014 certP10014))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10015 certP10015))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10016 certP10016))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10017 certP10017))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10018 certP10018))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10019 certP10019))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10020 certP10020))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10021 certP10021))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10022 certP10022))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10023 certP10023))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10024 certP10024))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10025 certP10025))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10026 certP10026))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10027 certP10027))
  · exact hopen csP10028 (by simp) rfl
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10029 certP10029))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10030 certP10030))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10031 certP10031))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10032 certP10032))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10033 certP10033))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10034 certP10034))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10035 certP10035))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10036 certP10036))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10037 certP10037))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10038 certP10038))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10039 certP10039))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10040 certP10040))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10041 certP10041))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10042 certP10042))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10043 certP10043))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10044 certP10044))
  · exact hopen csP10045 (by simp) rfl
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10046 certP10046))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10047 certP10047))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10048 certP10048))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10049 certP10049))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10050 certP10050))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10051 certP10051))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10052 certP10052))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10053 certP10053))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10054 certP10054))
  · exact hopen csP10055 (by simp) rfl
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10056 certP10056))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10057 certP10057))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10058 certP10058))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10059 certP10059))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10060 certP10060))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10061 certP10061))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10062 certP10062))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10063 certP10063))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10064 certP10064))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10065 certP10065))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10066 certP10066))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10067 certP10067))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10068 certP10068))
  · exact hopen csP10069 (by simp) rfl
  · exact hopen csP10070 (by simp) rfl
  · exact hopen csP10071 (by simp) rfl
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10072 certP10072))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10073 certP10073))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10074 certP10074))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10075 certP10075))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10076 certP10076))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10077 certP10077))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10078 certP10078))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10079 certP10079))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10080 certP10080))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10081 certP10081))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10082 certP10082))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10083 certP10083))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10084 certP10084))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10085 certP10085))
  · exact hopen csP10086 (by simp) rfl
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10087 certP10087))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10088 certP10088))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10089 certP10089))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10090 certP10090))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10091 certP10091))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10092 certP10092))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10093 certP10093))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10094 certP10094))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10095 certP10095))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10096 certP10096))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10097 certP10097))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10098 certP10098))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10099 certP10099))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10100 certP10100))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10101 certP10101))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10102 certP10102))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10103 certP10103))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP10104 certP10104))
  · exact hopen csP10105 (by simp) rfl

/-- **Every canonical profile of degree 10 is excluded.** -/
theorem certTen (cs : List Comp) (hcs : cs ∈ profiles 10)
    (hopen : ∀ cs' ∈ [csP10028, csP10045, csP10055, csP10069, csP10070, csP10071, csP10086, csP10105], InternalExcludedCanon 10 cs' ∨
      HandExcludedCanon 10 cs' ∨ CanonicalSeparating 10 cs' (14 : ℕ)) :
    InternalExcludedCanon 10 cs ∨ HandExcludedCanon 10 cs ∨ CanonicalSeparating 10 cs (14 : ℕ) :=
  certTen_cases cs hcs (fun cs' hmem _ => hopen cs' hmem)

/-- **Every canonical profile of degree 10 outside the eight open profiles is excluded.** -/
theorem certTen_not_open (cs : List Comp) (hcs : cs ∈ profiles 10)
    (hnot : cs ∉ [csP10028, csP10045, csP10055, csP10069, csP10070, csP10071, csP10086, csP10105]) :
    InternalExcludedCanon 10 cs ∨ HandExcludedCanon 10 cs ∨ CanonicalSeparating 10 cs (14 : ℕ) :=
  certTen_cases cs hcs (fun _ hmem heq => absurd (heq ▸ hmem) hnot)

end LeapsInBounds.Proofs.MaskCerts
