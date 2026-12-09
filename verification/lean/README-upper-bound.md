# Lean: outer-vertex sampling identities for the 26-vertex upper bound

`SamplingIdentities.lean` is core Lean 4 (no mathlib), no `sorry`, no
`native_decide`.  Build and check:

```powershell
cd verification/lean
lean -o SamplingIdentities.olean SamplingIdentities.lean
$env:LEAN_PATH=(Get-Location).Path; lean AxiomsSampling.lean
```

## What is machine-checked

| theorem | statement |
|---|---|
| `zsum_erase` | removing one element from a `Nodup` list lowers the sum by exactly that element's value |
| `dpair_mul` | **exchangeability**: `Σ_{x≠y} i x * j y = (Σ i)(Σ j) − Σ_x i x·j x` |
| `dpair_const` | `Σ_{x≠y} c = c · M(M−1)` |
| `dpair_xonly` | `Σ_{x≠y} g x = (Σ g)(M−1)` |
| `five_root_row` | `Σ_x (M·inc x − cap) = M·(I − cap)`, and `≤ 0` when `I ≤ cap` |
| `four_root_product_row` | the `c*d` row equals `M(M−1)·(−ca·cb + I·cb + ca·J − I·J)` |
| `four_root_product_row_nonpos` | that bracket is `≤ 0` given `I ≤ ca`, `J ≤ cb` |
| `four_root_power_row` | the `name@ell` row equals `−M(M−1)·(I−ell)(I−ell−1)` |
| `four_root_power_row_nonpos` | non-positive with **no** side condition |
| `mul_pred_nonneg` | `0 ≤ K(K−1)` for every integer `K` |

`M l` is `26 − k` for a `k`-vertex root (`k = 4` gives `M = 22`, `k = 5` gives
`M = 21`), so the pair count `M(M−1)` is `462` resp. `420`.

Axiom dependencies (`#print axioms`): `propext`, `Quot.sound`, and
`Classical.choice` (the last comes from `List.erase`'s decidable/BEq machinery,
not from any classical case split in a proof).  No `sorryAx`, no
`native_decide`, no custom axioms.

## Correspondence with the certificate rows

The 26-vertex certificate has 1936 rows; the 104 with positive weight are named
`k/<root>/<key>`.  The three key families are exactly the three theorems:

* `<key> = d0`, `e01`, … (five-root rows): capacity `13 − (red degree inside the
  root)` for `d_v`, or `(2 if red else 9) − (pages inside the root)` for `e_ab`.
  The hypothesis `I ≤ cap` is `red degree ≤ 13` resp. `spine pages ≤ 2 / 9`.
* `<key> = a*b` (four-root product rows): `ca`, `cb` are the two remaining
  capacities, `I`, `J` the corresponding outside counts.
* `<key> = a@ell` (four-root power rows): `(K − ell)(K − ell − 1) ≥ 0`, and the
  idepotency `i x · i x = i x` of the indicator identifies `Σ i x i x` with `I`.

## What is still missing between these lemmas and `R(B_3,B_10) ≤ 26`

1. **Colouring → rows.**  For `colour : Fin 26 → Fin 26 → Bool`, define the
   outside list of a root, the indicators, and capacities.  Missing: the
   aggregation identity that the class-count vector `x` (counts of ordered
   6-tuples per isomorphism class) and a row vector satisfy
   `(row · x) = Σ_{roots of that type} (sum over outside points)`, including the
   multiplicities of the root patterns and the `6!` label permutations.
2. **Inside/outside split of the pages.**  The generator's `used` counts pages
   *inside* the root whereas the lemmas count outside points `I`.  Missing: the
   arithmetic `outside pages = total pages − inside pages`, so that the spine
   condition `total ≤ 2` (red) / `≤ 9` (blue) gives `I ≤ cap`.
3. **Red-degree lemma.**  `d_v` rows need `Δ_red ≤ 13` at order 26 (the peer
   derivation actually gives `Δ_red ≤ 12` for `n ≥ 23`), i.e. the statement that
   the root neighbourhood plus outside vertices cannot carry the extra page.
   This is *not* proved here; it is a separate six/seven-vertex argument.
4. **Finite assembly.**  Two kernel-checkable computations are still outside
   Lean: (a) that all 104 weights are non-negative integers and the weighted sum
   of the row combinations is `≤ 0` for every colouring (a linear-combination
   lemma over 104 rows); (b) the column positivity, i.e. a `104 × 156` integer
   matrix product whose every entry is `≥ 1,039,925,848 > 0`.  (b) is currently
   checked in Python by `verification/check_dual.py`, which
   rebuilds the matrix from first principles and reproduces the claimed minimum
   exactly.  Porting it to Lean must avoid `native_decide`; `decide` on the
   closed `Int` inequality is the intended route.
5. **Counting vector.**  That the ordered-6-tuple counts are non-negative and
   not all zero, so a strictly positive column sum gives the contradiction.

Item 1–3 are routine but long; item 4(b) is the only genuinely sized
computation, and it is already independently checked with exact integer arithmetic.
