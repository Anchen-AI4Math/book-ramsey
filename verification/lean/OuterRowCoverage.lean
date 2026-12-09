module
public import Init.Data.List.Range

@[expose] public section
namespace OuterRowCoverage

/-- Population of the low byte, using successive sums of adjacent bit fields. -/
def pop8 (x : Nat) : Nat :=
  let a := (x &&& 85) + ((x >>> 1) &&& 85)
  let b := (a &&& 51) + ((a >>> 2) &&& 51)
  (b &&& 15) + ((b >>> 4) &&& 15)

def pop16 (x : Nat) := pop8 x + pop8 (x >>> 8)

structure Limits where
  forbidden : Nat
  upper : List (Nat × Nat)

def localOK (r : Limits) (x : Nat) : Bool :=
  (x &&& r.forbidden == 0) &&
    r.upper.all (fun p => decide (pop16 (x &&& p.1) ≤ p.2))

/-- A byte table is supplied once and checked independently of all sixteen rows. -/
def poolOK (pool : Nat → List Nat) : Bool :=
  (List.range 256).all (fun x => (pool (pop8 x)).contains x)

theorem byByteBlock (p : Nat → Bool)
    (blocks : ∀ b < 16, (List.range' (16*b) 16).all p = true)
    {x : Nat} (hx : x < 256) : p x = true :=
  List.all_eq_true.mp (blocks (x/16) (by omega)) x
    (List.mem_range'.mpr ⟨x%16, by omega, by omega⟩)

def accepted (pool : Nat → List Nat) (r : Limits) (hi : Nat) : List Nat :=
  if pop8 hi ≤ 6 then
    ((pool (6-pop8 hi)).map (fun lo => 256*hi+lo)).filter (localOK r)
  else []

def part (pool : Nat → List Nat) (r : Limits) (b : Nat) : List Nat :=
  (List.range' (16*b) 16).flatMap (accepted pool r)

def catalogue (pool : Nat → List Nat) (r : Limits) : List Nat :=
  (List.range 16).flatMap (part pool r)

theorem complete {pool : Nat → List Nat} (hp : poolOK pool = true)
    (r : Limits) {hi lo : Nat} (hh : hi < 256) (hl : lo < 256)
    (six : pop8 hi + pop8 lo = 6) (legal : localOK r (256*hi+lo) = true) :
    256*hi+lo ∈ catalogue pool r := by
  have hpool : lo ∈ pool (pop8 lo) :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hp lo (List.mem_range.mpr hl))
  have diff : 6-pop8 hi = pop8 lo := by omega
  apply List.mem_flatMap.mpr
  refine ⟨hi/16, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
  refine ⟨hi, ?_, ?_⟩
  · exact List.mem_range'.mpr ⟨hi%16, by omega, by omega⟩
  · simp only [accepted, if_pos (show pop8 hi ≤ 6 by omega), diff, List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨lo, hpool, rfl⟩, legal⟩

/-- Same colexicographic decoder as EightCycleRowModel, without the graph imports. -/
def binomial (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => binomial n k * (n-k) / (k+1)

def unrank : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | b+1, k, i =>
    let split := binomial b k
    if i < split then unrank b k i
    else 2^b + unrank b (k-1) (i-split)

def maskOf (i : Nat) := unrank 16 6 (i % 8008)
end OuterRowCoverage
