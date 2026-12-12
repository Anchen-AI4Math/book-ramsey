module

public import LeapsInBounds.Proofs.BookRamseyMaskReasons
public import LeapsInBounds.Proofs.BookRamseyMaskReflection
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk00
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk01
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk02
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk03
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk04
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk05
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk06
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk07
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk08
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk09
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk10
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk11
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk12
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk13
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk14
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk15
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk16
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk17
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk18
public import LeapsInBounds.Proofs.MaskCerts.D11Chunk19
@[expose] public section

namespace LeapsInBounds.Proofs.MaskCerts

/- The membership disjunction below has one disjunct per canonical profile of
degree 11 (156), so the default `simp` recursion budget is too small for it.
This is a budget for the elaborator, not an extra assumption. -/
set_option maxRecDepth 400000

open LeapsInBounds.Proofs.BookRamseyCanonicalProfiles
open LeapsInBounds.Proofs.BookRamseyMaskReflection
open LeapsInBounds.Proofs.BookRamseyMaskReasons
open LeapsInBounds.Proofs.BookRamseyProfileTransport

/-- **Every canonical profile of degree 11 is excluded.** -/
theorem certEleven (cs : List Comp) (hcs : cs ∈ profiles 11) :
    InternalExcludedCanon 11 cs ∨ HandExcludedCanon 11 cs ∨ CanonicalSeparating 11 cs (13 : ℕ) := by
  have htrue : profiles 11 = [csP11000, csP11001, csP11002, csP11003, csP11004, csP11005, csP11006, csP11007, csP11008, csP11009, csP11010, csP11011, csP11012, csP11013, csP11014, csP11015, csP11016, csP11017, csP11018, csP11019, csP11020, csP11021, csP11022, csP11023, csP11024, csP11025, csP11026, csP11027, csP11028, csP11029, csP11030, csP11031, csP11032, csP11033, csP11034, csP11035, csP11036, csP11037, csP11038, csP11039, csP11040, csP11041, csP11042, csP11043, csP11044, csP11045, csP11046, csP11047, csP11048, csP11049, csP11050, csP11051, csP11052, csP11053, csP11054, csP11055, csP11056, csP11057, csP11058, csP11059, csP11060, csP11061, csP11062, csP11063, csP11064, csP11065, csP11066, csP11067, csP11068, csP11069, csP11070, csP11071, csP11072, csP11073, csP11074, csP11075, csP11076, csP11077, csP11078, csP11079, csP11080, csP11081, csP11082, csP11083, csP11084, csP11085, csP11086, csP11087, csP11088, csP11089, csP11090, csP11091, csP11092, csP11093, csP11094, csP11095, csP11096, csP11097, csP11098, csP11099, csP11100, csP11101, csP11102, csP11103, csP11104, csP11105, csP11106, csP11107, csP11108, csP11109, csP11110, csP11111, csP11112, csP11113, csP11114, csP11115, csP11116, csP11117, csP11118, csP11119, csP11120, csP11121, csP11122, csP11123, csP11124, csP11125, csP11126, csP11127, csP11128, csP11129, csP11130, csP11131, csP11132, csP11133, csP11134, csP11135, csP11136, csP11137, csP11138, csP11139, csP11140, csP11141, csP11142, csP11143, csP11144, csP11145, csP11146, csP11147, csP11148, csP11149, csP11150, csP11151, csP11152, csP11153, csP11154, csP11155] := by decide

  have hsub : ∀ cs' ∈ profiles 11, cs' ∈ [csP11000, csP11001, csP11002, csP11003, csP11004, csP11005, csP11006, csP11007, csP11008, csP11009, csP11010, csP11011, csP11012, csP11013, csP11014, csP11015, csP11016, csP11017, csP11018, csP11019, csP11020, csP11021, csP11022, csP11023, csP11024, csP11025, csP11026, csP11027, csP11028, csP11029, csP11030, csP11031, csP11032, csP11033, csP11034, csP11035, csP11036, csP11037, csP11038, csP11039, csP11040, csP11041, csP11042, csP11043, csP11044, csP11045, csP11046, csP11047, csP11048, csP11049, csP11050, csP11051, csP11052, csP11053, csP11054, csP11055, csP11056, csP11057, csP11058, csP11059, csP11060, csP11061, csP11062, csP11063, csP11064, csP11065, csP11066, csP11067, csP11068, csP11069, csP11070, csP11071, csP11072, csP11073, csP11074, csP11075, csP11076, csP11077, csP11078, csP11079, csP11080, csP11081, csP11082, csP11083, csP11084, csP11085, csP11086, csP11087, csP11088, csP11089, csP11090, csP11091, csP11092, csP11093, csP11094, csP11095, csP11096, csP11097, csP11098, csP11099, csP11100, csP11101, csP11102, csP11103, csP11104, csP11105, csP11106, csP11107, csP11108, csP11109, csP11110, csP11111, csP11112, csP11113, csP11114, csP11115, csP11116, csP11117, csP11118, csP11119, csP11120, csP11121, csP11122, csP11123, csP11124, csP11125, csP11126, csP11127, csP11128, csP11129, csP11130, csP11131, csP11132, csP11133, csP11134, csP11135, csP11136, csP11137, csP11138, csP11139, csP11140, csP11141, csP11142, csP11143, csP11144, csP11145, csP11146, csP11147, csP11148, csP11149, csP11150, csP11151, csP11152, csP11153, csP11154, csP11155] := by

    rw [htrue]

    decide
  have hmem : cs ∈ [csP11000, csP11001, csP11002, csP11003, csP11004, csP11005, csP11006, csP11007, csP11008, csP11009, csP11010, csP11011, csP11012, csP11013, csP11014, csP11015, csP11016, csP11017, csP11018, csP11019, csP11020, csP11021, csP11022, csP11023, csP11024, csP11025, csP11026, csP11027, csP11028, csP11029, csP11030, csP11031, csP11032, csP11033, csP11034, csP11035, csP11036, csP11037, csP11038, csP11039, csP11040, csP11041, csP11042, csP11043, csP11044, csP11045, csP11046, csP11047, csP11048, csP11049, csP11050, csP11051, csP11052, csP11053, csP11054, csP11055, csP11056, csP11057, csP11058, csP11059, csP11060, csP11061, csP11062, csP11063, csP11064, csP11065, csP11066, csP11067, csP11068, csP11069, csP11070, csP11071, csP11072, csP11073, csP11074, csP11075, csP11076, csP11077, csP11078, csP11079, csP11080, csP11081, csP11082, csP11083, csP11084, csP11085, csP11086, csP11087, csP11088, csP11089, csP11090, csP11091, csP11092, csP11093, csP11094, csP11095, csP11096, csP11097, csP11098, csP11099, csP11100, csP11101, csP11102, csP11103, csP11104, csP11105, csP11106, csP11107, csP11108, csP11109, csP11110, csP11111, csP11112, csP11113, csP11114, csP11115, csP11116, csP11117, csP11118, csP11119, csP11120, csP11121, csP11122, csP11123, csP11124, csP11125, csP11126, csP11127, csP11128, csP11129, csP11130, csP11131, csP11132, csP11133, csP11134, csP11135, csP11136, csP11137, csP11138, csP11139, csP11140, csP11141, csP11142, csP11143, csP11144, csP11145, csP11146, csP11147, csP11148, csP11149, csP11150, csP11151, csP11152, csP11153, csP11154, csP11155] := hsub cs hcs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11000 certP11000))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11001 certP11001))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11002 certP11002))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11003 certP11003))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11004 certP11004))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11005 certP11005))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11006 certP11006))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11007 certP11007))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11008 certP11008))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11009 certP11009))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11010 certP11010))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11011 certP11011))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11012 certP11012))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11013 certP11013))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11014 certP11014))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11015 certP11015))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11016 certP11016))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11017 certP11017))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11018 certP11018))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11019 certP11019))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11020 certP11020))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11021 certP11021))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11022 certP11022))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11023 certP11023))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11024 certP11024))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11025 certP11025))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11026 certP11026))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11027 certP11027))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11028 certP11028))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11029 certP11029))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11030 certP11030))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11031 certP11031))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11032 certP11032))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11033 certP11033))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11034 certP11034))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11035 certP11035))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11036 certP11036))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11037 certP11037))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11038 certP11038))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11039 certP11039))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11040 certP11040))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11041 certP11041))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11042 certP11042))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11043 certP11043))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11044 certP11044))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11045 certP11045))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11046 certP11046))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11047 certP11047))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11048 certP11048))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11049 certP11049))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11050 certP11050))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11051 certP11051))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11052 certP11052))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11053 certP11053))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11054 certP11054))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11055 certP11055))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11056 certP11056))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11057 certP11057))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11058 certP11058))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11059 certP11059))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11060 certP11060))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11061 certP11061))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11062 certP11062))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11063 certP11063))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11064 certP11064))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11065 certP11065))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11066 certP11066))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11067 certP11067))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11068 certP11068))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11069 certP11069))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11070 certP11070))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11071 certP11071))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11072 certP11072))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11073 certP11073))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11074 certP11074))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11075 certP11075))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11076 certP11076))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11077 certP11077))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11078 certP11078))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11079 certP11079))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11080 certP11080))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11081 certP11081))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11082 certP11082))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11083 certP11083))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11084 certP11084))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11085 certP11085))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11086 certP11086))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11087 certP11087))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11088 certP11088))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11089 certP11089))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11090 certP11090))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11091 certP11091))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11092 certP11092))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11093 certP11093))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11094 certP11094))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11095 certP11095))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11096 certP11096))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11097 certP11097))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11098 certP11098))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11099 certP11099))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11100 certP11100))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11101 certP11101))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11102 certP11102))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11103 certP11103))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11104 certP11104))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11105 certP11105))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11106 certP11106))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11107 certP11107))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11108 certP11108))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11109 certP11109))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11110 certP11110))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11111 certP11111))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11112 certP11112))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11113 certP11113))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11114 certP11114))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11115 certP11115))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11116 certP11116))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11117 certP11117))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11118 certP11118))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11119 certP11119))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11120 certP11120))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11121 certP11121))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11122 certP11122))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11123 certP11123))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11124 certP11124))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11125 certP11125))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11126 certP11126))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11127 certP11127))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11128 certP11128))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11129 certP11129))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11130 certP11130))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11131 certP11131))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11132 certP11132))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11133 certP11133))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11134 certP11134))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11135 certP11135))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11136 certP11136))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11137 certP11137))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11138 certP11138))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11139 certP11139))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11140 certP11140))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11141 certP11141))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11142 certP11142))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11143 certP11143))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11144 certP11144))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11145 certP11145))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11146 certP11146))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11147 certP11147))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11148 certP11148))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11149 certP11149))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11150 certP11150))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11151 certP11151))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11152 certP11152))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11153 certP11153))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11154 certP11154))
  · exact Or.inr (Or.inr (canonicalSeparating_of_checkList wtP11155 certP11155))

end LeapsInBounds.Proofs.MaskCerts
