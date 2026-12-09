"""Check one archived degree-ten leaf with the Lean semantic block matcher."""

from collections import defaultdict
import gzip
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from baseline import baseline
from exact.local_driver import check_pressure, restrict
from verification.lean_cnf_bridge import ROOT, VERSION, check, progress
from verification.lean_lrat_ranges import RAMSEY_FILES, execute, sha


DECODER_RUN = "8e465f8e-c962-4f28-b341-57077eada440"
RANGE = [21, 25]
MODULES = ("RamseyCNFBridge", "RamseyStructuralCNF", "RamseyLexIntervalCNF",
           "RamseySharedCNF", "RamseyNumberedTape")


def descriptor(block):
    kind = block["kind"]
    if kind == "triangle":
        sides = block["sides"]
        color = int(sides[0] > 0)
        if len(sides) != 3 or any((side > 0) != color for side in sides):
            raise ValueError("Triangle sides must all use the same color")
        return [0, color, *map(abs, sides), block["output"]]
    if kind == "unit":
        return [1, block["literal"]]
    if kind == "counter":
        gate = block["gate"]
        return [2, block["cap"], 0 if gate is None else gate, *block["inputs"]]
    if kind == "lex":
        return [3, *(v for pair in block["pairs"] for v in pair)]
    if kind == "spine":
        return [4, block["edge"], block["zero"], *block["endpoints"], *block["pages"]]
    if kind == "at_least_two" and len(block["prefix"]) == 1:
        return [5, *block["prefix"], *block["inputs"]]
    raise ValueError(f"Unknown descriptor layout: {kind}")


def write_descriptors(decoder, destination, expected):
    with gzip.open(decoder, "rt", encoding="utf-8") as stream:
        payload = json.load(stream)
    atoms, blocks = payload["atoms"], payload["blocks"]
    if payload["count_interval"] != RANGE or len(atoms) != expected["variables"] + 1:
        raise ValueError("Decoder metadata disagrees with the archived formula")
    bindings = defaultdict(list)
    auxiliary = 0
    for identifier, atom in enumerate(atoms[1:], 1):
        if atom[0] in {"count", "equal_prefix"}:
            bindings[atom[1]].append((identifier, atom[0], atom[2:]))
            auxiliary += 1

    with destination.open("x", encoding="ascii", newline="\n") as stream:
        stream.write(f"{len(blocks)} {auxiliary}\n")
        next_clause = 1
        for index, block in enumerate(blocks):
            start, width = block["first_clause"], block["clause_count"]
            if start != next_clause:
                raise ValueError(f"Unexpected clause index in block {index}")
            next_clause += width
            kind, *fields = descriptor(block)
            ids = bindings.pop(index, [])
            base = ids[0][0] if ids else 0
            if kind == 2 and fields[0] < len(block["inputs"]):
                marks = [("count", [i, j]) for i in range(len(block["inputs"]))
                         for j in range(1, min(i, fields[0]) + 1)]
            elif kind == 3:
                marks = [("equal_prefix", [i]) for i in range(len(block["pairs"]) - 1)]
            else:
                marks = []
            if ids != [(base+i, label, params) for i, (label, params) in enumerate(marks)]:
                raise ValueError(f"Auxiliary numbering mismatch in block {index}")
            stream.write(" ".join(map(str, (kind, width, base, *fields))) + "\n")
    if bindings or next_clause != expected["clauses"] + 1:
        raise ValueError("Extra auxiliaries or clauses outside the descriptor tape")
    return len(blocks), auxiliary


def run():
    caps = restrict(memory_mib=680, minimum_mib=680, concurrent_jobs=1)
    print("local caps", json.dumps(caps), flush=True)
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    lean = elan / "toolchains" / f"leanprover--lean4---v{VERSION}" / "bin" / (
        "lean.exe" if os.name == "nt" else "lean")
    out = RAMSEY_FILES / "lean-numbered-tape" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_NUM_THREADS="1")

    progress("verify", 0, 1)
    print("1024 five-vertex colourings and K11,11", baseline(), flush=True)
    version = check(lean, ["--version"], env, out / "version.log")["output"]
    if f"version {VERSION}," not in version:
        raise ValueError(f"Unexpected Lean version: {version}")
    progress("verify", 1, 1)

    archive = RAMSEY_FILES / "degree-ten-semantic-decoder" / DECODER_RUN
    catalog = json.loads((archive / "report.json").read_bytes())
    row = next(case for case in catalog["cases"] if case["range"] == RANGE)
    input_cnf = RAMSEY_FILES / "all-ten-pages" / row["source_run"] / "count-21-25" / "formula.cnf"
    decoder = archive / row["decoder_file"]
    if sha(input_cnf) != row["cnf_sha256"] or sha(decoder) != row["decoder_sha256"]:
        raise ValueError("Archived CNF or decoder hash mismatch")
    tape = out / "count-21-25.tape"
    blocks, auxiliary = write_descriptors(decoder, tape, row)

    probe = ROOT / "CheckRamseyNumberedTape.lean"
    comparison = ROOT / "CompareRamseyNumberedTape.lean"
    for source in [*(ROOT / f"{name}.lean" for name in MODULES), probe, comparison]:
        shutil.copyfile(source, out / source.name)
    with TemporaryDirectory() as scratch:
        env["LEAN_PATH"] = scratch
        total = len(MODULES) + 1
        progress("kernel", 0, total)
        for step, module in enumerate(MODULES, 1):
            result = Path(scratch) / f"{module}.olean"
            check(lean, ["--root", ROOT, "-o", result, ROOT / f"{module}.lean"], env,
                  out / f"{module}.log")
            shutil.copyfile(result, out / result.name)
            progress("kernel", step, total)
        imported = check(lean, ["--root", ROOT, probe], env, out / "kernel-controls.log")
        for theorem in ("matchesBlock_clause", "matchedTape_model"):
            if f"'RamseyCNF.{theorem}'" not in imported["output"]:
                raise ValueError(f"Missing kernel theorem: {theorem}")
        progress("kernel", total, total, imported_theorems=2, kernel_controls=2)

        progress("compare", 0, 2)
        verified = check(lean, ["--run", comparison, input_cnf, tape], env, out / "positive.log")
        expected = f"NUMBERED_TAPE_OK {row['variables']} {row['clauses']} {blocks} {auxiliary}"
        if verified["output"] != expected:
            raise ValueError(f"Unexpected Lean output: {verified['output']}")
        progress("compare", 1, 2, matched_blocks=blocks, matched_clauses=row["clauses"])

        check_pressure()
        tampered = Path(scratch) / "tampered.cnf"
        with input_cnf.open("rb") as source, tampered.open("xb") as target:
            target.write(source.readline())
            clause = source.readline()
            if not clause.startswith(b"-1 -2 -25 301 "):
                raise ValueError("Unexpected first clause for sign-flip control")
            target.write(clause[1:])
            shutil.copyfileobj(source, target)
        rc, negative, seconds, free = execute([lean, "-j1", "--run", comparison, tampered, tape], env)
        (out / "negative.log").write_text(negative + "\n", encoding="utf-8")
        if not rc or "Semantic mismatch at block 1, first clause 1" not in negative:
            raise ValueError(f"Lean failed the sign-flip control: {rc} {negative}")

    report = {
        "scope": "Generic model transfer and two small kernel checks; full archive compared by Lean execution.",
        "remaining": "Concrete kernel reduction of the full match and graph-side block conditions.",
        "range": RANGE, "variables": row["variables"], "clauses": row["clauses"],
        "blocks": blocks, "auxiliary_variables": auxiliary, "resources": caps,
        "lean_version": version, "lean_sha256": sha(lean), "cnf_sha256": row["cnf_sha256"],
        "descriptor_sha256": sha(tape), "decoder_sha256": row["decoder_sha256"],
        "kernel": imported, "positive": verified,
        "negative": {"exit_code": rc, "seconds": seconds, "minimum_available_mib": free},
    }
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report), flush=True)
    progress("compare", 2, 2, matched_blocks=blocks, matched_clauses=row["clauses"], rejected_controls=1)
