"""Emit Lean proofs for exact numbered rows sliced from the archived CNFs."""

def lean_clauses(clauses):
    def literal(value):
        return f"({abs(value)-1}, {str(value > 0).lower()})"

    return "[\n" + ",\n".join("[" + ", ".join(map(literal, c)) + "]" for c in clauses) + "]"


def row_layout(bounds):
    """Return one record per input to an active forward counter, in DIMACS order."""
    lower, upper = bounds
    positions = []
    keys = []
    for side, cap in (("upper",upper-1), ("lower",25-lower)):
        if cap == 24:
            continue
        if not 1 <= cap < 24:
            raise ValueError("Unexpected cap in the six degree-ten intervals")
        keys.extend(f".{side} {j} {t}" for j in range(1,24) for t in range(1,min(j,cap)+1))
        for j in range(24):
            overflow = int(j >= cap)
            updates = min(j,cap) + min(j+1,cap) if j < 23 else 0
            positions.append((side == "upper", j, overflow + updates))
    return positions, keys


def numbered_leaf(out, i, keys, suffix, bounds):
    name = f"DegreeTenPositionSuffix{i}"
    positions, expected_keys = row_layout(bounds)
    if expected_keys != keys or sum(size for _,_,size in positions) != len(suffix):
        raise ValueError(f"Counter boundaries or fresh variable numbering disagree for {bounds}")

    def emit(module, imports, declarations):
        src = ["import " + dep for dep in imports]
        src += ["open Std.Sat", "open LeapsInBounds.BookRamsey.DegreeTenRange",
                "open LeapsInBounds.BookRamsey.DegreeTenRange.Rows", "namespace " + name,
                "set_option maxRecDepth 8192", "set_option maxHeartbeats 8000000"]
        (out/(module+".lean")).write_text(
            "\n".join(src + declarations + ["end " + name,""]), encoding="utf8")

    parts = []
    labels = []
    offset = 0
    for start in range(0,len(positions),4):
        module = f"{name}Part{start//4:02d}"
        decls = []
        for upper, j, size in positions[start:start+4]:
            label = f"{'upper' if upper else 'lower'}Row{j}"
            raw = suffix[offset:offset+size]
            offset += size
            decls += [f"def {label} : CheckedRow ({i} : Fin 6) where",
                      f"  position := ({str(upper).lower()}, {j})",
                      "  raw := " + lean_clauses(raw), "  checked := by rfl"]
            labels.append(label)
        emit(module, ["DegreeTenCounterRows"], decls)
        parts.append(module)

    first_side, first_j, first_size = positions[0]
    corrupted = [list(c) for c in suffix[:first_size]]
    corrupted[0][0] = -corrupted[0][0]
    decls = [f"def rows : List (CheckedRow ({i} : Fin 6)) := [" + ", ".join(labels) + "]",
             "def clauses := rows.flatMap CheckedRow.raw",
             f"theorem ordered : rows.map CheckedRow.position = positions {i} := by rfl",
             f"theorem decoded : clauses.map (CNF.Clause.relabel (number {i})) = template {i} :=",
             "  checked_suffix rows ordered",
             "private def flipped : List (CNF.Clause Nat) := " + lean_clauses(corrupted),
             f"theorem rejects_flipped_sign : flipped.map (CNF.Clause.relabel (number {i})) ≠",
             f"    semanticRow {i} ({str(first_side).lower()}, {first_j}) := by decide +kernel",
             f"private def swapped := {labels[1]} :: {labels[0]} :: rows.drop 2",
             f"theorem rejects_swapped_rows : swapped.map CheckedRow.position ≠ positions {i} := by",
             "  intro eq",
             f"  have diff : (swapped.map CheckedRow.position).take 2 ≠ (positions {i}).take 2 := by decide +kernel",
             "  exact diff (congrArg (List.take 2) eq)",
             "#print axioms decoded", "#print axioms rejects_flipped_sign", "#print axioms rejects_swapped_rows"]
    emit(name, parts, decls)
    return name


def numbered_archive(out, names):
    module = "DegreeTenPositionArchive"
    src = ["import " + name for name in names]
    src += ["open Std.Sat", "open LeapsInBounds.BookRamsey.DegreeTenRange",
            "open LeapsInBounds.BookRamsey.DegreeTenRange.Rows", "namespace " + module,
            "def clauses : Fin 6 → List (CNF.Clause Nat)"]
    src += [f"  | {i if i<5 else '_'} => {name}.clauses" for i,name in enumerate(names)]
    src += ["theorem decoded (i : Fin 6) : (clauses i).map (CNF.Clause.relabel (number i)) = template i := by",
            "  have cases6 : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide",
            "  rcases cases6 i with h | h | h | h | h | h"]
    src += [f"  · subst i; simpa only [clauses] using {name}.decoded" for name in names]
    src += ["theorem archived_common_unsat (common : CNF Nat)",
            "    (old : ∀ v, common.VarMem v → v < cutoff)",
            "    (refuted : ∀ i, (common ++ (⟨(clauses i).toArray⟩ : CNF Nat)).Unsat) : common.Unsat :=",
            "  common_unsat_of_renamings common number fixes_old clauses old decoded refuted",
            "#print axioms archived_common_unsat", "end " + module, ""]
    (out/(module+".lean")).write_text("\n".join(src), encoding="utf8")
    return module
