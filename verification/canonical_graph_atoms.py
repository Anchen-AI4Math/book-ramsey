"""Connect the numbered common-prefix graph atoms to canonical graph inputs."""

from collections import Counter
import gzip
from itertools import combinations
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from baseline import baseline
from exact.local_driver import restrict
from verification.lean_cnf_bridge import ROOT, VERSION, check, progress
from verification.lean_lrat_ranges import RAMSEY_FILES, sha
from verification.lean_numbered_tape import DECODER_RUN, RANGE


MODULES = ("RamseyCNFBridge", "RamseyStructuralCNF", "RamseyLexIntervalCNF",
           "RamseySharedCNF", "RamseyCanonicalGraphAtoms")
THEOREMS = ("canonicalEdge_eval", "canonicalPage_eval", "canonicalPageCount",
            "canonicalDegreeCount", "canonicalPageUpper_condition", "canonicalDegreeLower_condition")


def compare_vector(actual, expected, role):
    if actual != expected:
        raise ValueError(f"Different numbered input vector at {role}")


def audit(decoder):
    with gzip.open(decoder, "rt", encoding="utf-8") as stream:
        data = json.load(stream)
    vertices = range(25)
    edges = list(combinations(vertices, 2))
    triangles = list(combinations(vertices, 3))
    atoms = data["atoms"]
    primitive = [None, *(["edge", u, v] for u, v in edges),
                 *(["triangle", red, *t] for t in triangles for red in (True, False))]
    if atoms[:len(primitive)] != primitive:
        raise ValueError("Wrong edge or triangle atom dictionary")
    ids = {tuple(atom): i for i, atom in enumerate(atoms[1:], 1)
           if atom[0] in {"edge", "triangle", "degree_ten", "zero_red_pages"}}
    counts = Counter(atom[0] for atom in atoms[1:] if tuple(atom) in ids)
    if counts != {"edge": 300, "triangle": 4600, "degree_ten": 25, "zero_red_pages": 300}:
        raise ValueError("Missing graph primitive")

    def edge(a, b):
        return ids["edge", min(a, b), max(a, b)]

    def pages(red, u, v):
        return [ids["triangle", red, *sorted((u, v, w))] for w in vertices if w not in (u, v)]

    def degree(v):
        return [edge(v, w) for w in vertices if w != v]

    checked = Counter()
    checks = set()
    for block in data["blocks"]:
        kind = block["kind"]
        role = block.get("role", [])
        if kind == "triangle":
            _, red, u, v, w = atoms[block["output"]]
            sign = 1 if red else -1
            compare_vector(block["sides"], [sign*edge(u, v), sign*edge(u, w), sign*edge(v, w)],
                           ["triangle", red, u, v, w])
            checked["triangle"] += 1
            checks.add(("triangle", red, u, v, w))
        if kind == "counter" and role[0] in ("red_pages", "blue_pages"):
            color, u, v = role
            red = color == "red_pages"
            cap = 2 if red else 9
            compare_vector([block["inputs"], block["cap"], block["gate"]], [pages(red, u, v), cap, None], role)
            checked[color] += 1
            checks.add(tuple(role))
        if kind == "counter" and role[0] in ("max_red_degree", "min_red_degree", "below_ten", "equal_ten"):
            name, v = role
            flag = ids["degree_ten", v]
            red = degree(v)
            blue = [-i for i in red]
            expected = {"max_red_degree": [red, 10, None], "min_red_degree": [blue, 17, None],
                        "below_ten": [red, 9, -flag], "equal_ten": [blue, 14, flag]}[name]
            compare_vector([block["inputs"], block["cap"], block["gate"]], expected, role)
            checked[name] += 1
            checks.add(tuple(role))
        if kind == "spine":
            _, u, v = atoms[block["edge"]]
            compare_vector([block["pages"], block["endpoints"], block["zero"]],
                           [pages(True, u, v), [ids["degree_ten", u], ids["degree_ten", v]],
                            ids["zero_red_pages", u, v]], ["spine", u, v])
            checked["spine"] += 1
            checks.add(("spine", u, v))
    if sum(checked.values()) != len(checks) or checked != {
        "triangle": 4600, "red_pages": 300, "blue_pages": 300, "spine": 300,
        "max_red_degree": 24, "min_red_degree": 24, "below_ten": 25, "equal_ten": 25,
    }:
        raise ValueError(f"Missing or duplicated graph obligations: {checked}")

    corrupt = pages(True, 0, 1)
    corrupt[0] = ids["triangle", True, 0, 2, 3]
    try:
        compare_vector(corrupt, pages(True, 0, 1), ["red_pages", 0, 1])
    except ValueError:
        pass
    else:
        raise ValueError("A triangle not on the spine was accepted as a page")
    return {"graph_atoms": counts, "matched_input_blocks": checked, "negative_controls": 1}


def run(*, compile_kernel: bool):
    caps = (restrict(memory_mib=680, minimum_mib=580) if compile_kernel
            else restrict(memory_mib=128, minimum_mib=96))
    print("local caps", json.dumps(caps), flush=True)
    out = RAMSEY_FILES / "canonical-graph-atoms" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    progress("verify", 0, 1)
    print("1024 five-vertex colourings and K11,11", baseline(), flush=True)
    progress("verify", 1, 1)

    progress("audit", 0, 1)
    archive = RAMSEY_FILES / "degree-ten-semantic-decoder" / DECODER_RUN
    catalog = json.loads((archive / "report.json").read_bytes())
    row = next(case for case in catalog["cases"] if case["range"] == RANGE)
    decoder = archive / row["decoder_file"]
    if sha(decoder) != row["decoder_sha256"]:
        raise ValueError("Archived decoder hash mismatch")
    checked = audit(decoder)
    print(json.dumps(checked), flush=True)
    progress("audit", 1, 1, matched_input_blocks=sum(checked["matched_input_blocks"].values()))

    if not compile_kernel:
        report = {"resources": caps, "decoder_sha256": row["decoder_sha256"],
                  "scope": "Concrete numbered inputs checked independently. Lean compilation is deferred.",
                  **checked}
        (out / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        return

    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    lean = elan / "toolchains" / f"leanprover--lean4---v{VERSION}" / "bin" / (
        "lean.exe" if os.name == "nt" else "lean")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    version = check(lean, ["--version"], env, out / "version.log")["output"]
    if f"version {VERSION}," not in version:
        raise ValueError(f"Unexpected Lean version: {version}")
    probe = ROOT / "CheckRamseyCanonicalGraphAtoms.lean"
    for source in [*(ROOT / f"{name}.lean" for name in MODULES), probe]:
        shutil.copyfile(source, out / source.name)
    total = len(MODULES) + 1
    with TemporaryDirectory() as scratch:
        env["LEAN_PATH"] = scratch
        progress("kernel", 0, total)
        for step, module in enumerate(MODULES, 1):
            result = Path(scratch) / f"{module}.olean"
            check(lean, ["--root", ROOT, "-o", result, ROOT / f"{module}.lean"], env,
                  out / f"{module}.log")
            shutil.copyfile(result, out / result.name)
            progress("kernel", step, total)
        imported = check(lean, ["--root", ROOT, probe], env, out / "kernel-controls.log")
        if any(f"'RamseyCNF.{name}'" not in imported["output"] for name in THEOREMS):
            raise ValueError("A canonical graph atom theorem is missing")
    report = {"resources": caps, "lean": version, "decoder_sha256": row["decoder_sha256"],
              "kernel": imported, "scope": "Symmetric Boolean graph assignment; platform PageCaps bridge is separate.",
              **checked}
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    progress("kernel", total, total, imported_theorems=len(THEOREMS))
