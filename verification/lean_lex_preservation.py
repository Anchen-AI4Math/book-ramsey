"""Verify that the shared archived comparisons are compressed full-edge moves."""

from collections import Counter
import gzip
from hashlib import sha256
from itertools import combinations, product
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from baseline import baseline
from exact.local_driver import check_pressure, restrict
from verification.lean_cnf_bridge import ROOT, VERSION, check, progress
from verification.lean_lrat_ranges import RAMSEY_FILES, sha
from verification.lean_numbered_tape import DECODER_RUN, RANGE


MODULES = ("RamseyCNFBridge", "RamseyStructuralCNF", "RamseyLexIntervalCNF", "RamseyLexPreservation")
EXPORTS = ("bad_of_notLex", "notLex_of_bad", "lexGood_of_compressed", "simultaneous_lex")


def validate_compression(full, short, fixed):
    if any(short[i][0] >= short[i+1][0] for i in range(len(short)-1)):
        raise ValueError("Shortened comparison is out of edge order")
    slots = set(short)
    if not slots.issubset(full):
        raise ValueError("Shortened comparison does not belong to the edge permutation")
    for e, image in full:
        if e == image or (e in fixed and fixed[e] == fixed.get(image)):
            continue
        if (e, image) not in slots and (image > e or (image, e) not in slots):
            raise ValueError(f"Missing or late representative for edge {e}")


def audit(decoder, controls):
    with gzip.open(decoder, "rt", encoding="utf-8") as stream:
        payload = json.load(stream)
    edges = list(combinations(range(25), 2))
    ids = {pair: i for i, pair in enumerate(edges, 1)}
    actual_ids = {(u, v): i for i, (kind, u, v) in enumerate(payload["atoms"][1:301], 1)
                  if kind == "edge"}
    if actual_ids != ids:
        raise ValueError("Primitive edge order differs from the archived order")

    ring = {tuple(sorted((3+j, 3+(j+1) % 8))) for j in range(8)}
    fixed = {ids[pair]: pair in ring for pair in combinations(range(1, 11), 2)}
    fixed.update({ids[0, v]: v <= 10 for v in range(1, 25)})
    units = [block["literal"] for block in payload["blocks"] if block["kind"] == "unit"
             and block["role"][0] == "fixed_root_neighbourhood"]
    if units != [i if red else -i for i, red in fixed.items()]:
        raise ValueError("Root unit clauses differ from the expected labelled graph")

    actions = {}
    for u, v in combinations(range(11, 25), 2):
        move = list(range(25))
        move[u], move[v] = move[v], move[u]
        actions["outside_swap", u, v] = move
    for swap, shift, sign in product((False, True), range(8), (-1, 1)):
        move = list(range(25))
        if swap:
            move[1:3] = [2, 1]
        for j in range(8):
            move[3+j] = 3+(shift+sign*j) % 8
        actions["root_stabilizer", swap, shift, sign] = move

    seen = set()
    families = Counter()
    records = []
    for block in payload["blocks"]:
        if block["kind"] != "lex":
            continue
        action = tuple(block["action"])
        if action in seen:
            raise ValueError("Duplicate comparison action")
        seen.add(action)
        move = actions[action]
        if sorted(move) != list(range(25)):
            raise ValueError("Action does not permute the vertices")
        full = [(ids[u,v], ids[tuple(sorted((move[u], move[v])))]) for u, v in edges]
        if any(fixed[i] != fixed.get(j) for i, j in full if i in fixed):
            raise ValueError("A move changes a root unit clause")
        short = list(map(tuple, block["pairs"]))
        validate_compression(full, short, fixed)
        if controls and action[0] == "outside_swap":
            # Reverse a singleton inside its actual transposition. Even when it
            # is moved back into sorted order, it cannot represent the earlier edge.
            first, *rest = short
            reversed_first = sorted([(first[1], first[0]), *rest])
            try:
                validate_compression(full, reversed_first, fixed)
            except ValueError as failure:
                if "late representative" not in str(failure):
                    raise
            else:
                raise ValueError("Reversing an early representative passed validation")
            controls = False
        families[action[0]] += 1
        pair_hash = sha256(json.dumps(short, separators=(",", ":")).encode("ascii")).hexdigest()
        records.append({"action": action, "comparisons": len(short), "pair_sha256": pair_hash,
                        "equal_fixed_moved_edges": sum(i != j and i in fixed for i, j in full),
                        "changed_edges": sum(i != j for i, j in full)})
    if seen != actions.keys() or families != {"outside_swap": 91, "root_stabilizer": 32}:
        raise ValueError("Archived action catalogue is incomplete")
    return {"edge_variables": len(edges), "fixed_units": len(fixed), "families": families,
            "comparisons": sum(row["comparisons"] for row in records), "actions": records}


def audit_archives():
    """Use the shared slot only for the lightweight concrete certificate check."""
    caps = restrict(memory_mib=192, minimum_mib=128)
    print("local caps", json.dumps(caps), flush=True)
    out = RAMSEY_FILES / "lex-preservation-audit" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    progress("verify", 0, 1)
    print("1024 five-vertex colourings and K11,11", baseline(), flush=True)
    progress("verify", 1, 1)

    archive = RAMSEY_FILES / "degree-ten-semantic-decoder" / DECODER_RUN
    catalog = json.loads((archive / "report.json").read_bytes())
    expected = [[1, 4], [5, 9], [10, 12], [13, 15], [16, 20], [21, 25]]
    if [row["range"] for row in catalog["cases"]] != expected:
        raise ValueError("Missing or reordered degree-ten interval")
    progress("audit", 0, len(expected))
    records = []
    shared = None
    verified = pairs = 0
    for step, row in enumerate(catalog["cases"], 1):
        check_pressure()
        decoder = archive / row["decoder_file"]
        if sha(decoder) != row["decoder_sha256"]:
            raise ValueError("Archived decoder hash mismatch")
        checked = audit(decoder, controls=True)
        if shared is None:
            shared = checked
        elif checked != shared:
            raise ValueError("The six leaves do not have the same ordered action catalogue")
        count = len(checked["actions"])
        verified += count
        pairs += checked["comparisons"]
        record = {"range": row["range"], "decoder_sha256": row["decoder_sha256"],
                  "verified_actions": count, "compared_pairs": checked["comparisons"],
                  "rejected_controls": 1}
        records.append(record)
        print(json.dumps(record), flush=True)
        progress("audit", step, len(expected), verified_actions=verified, verified_pairs=pairs)
    report = {"resources": caps, "verified_actions": verified, "verified_pairs": pairs,
              "scope": "Concrete archived actions and compressed comparisons. Lean compilation is deferred.",
              "shared": shared, "leaves": records, "rejected_controls": len(records)}
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


def run():
    caps = restrict(memory_mib=680, minimum_mib=680, concurrent_jobs=1)
    print("local caps", json.dumps(caps), flush=True)
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    lean = elan / "toolchains" / f"leanprover--lean4---v{VERSION}" / "bin" / (
        "lean.exe" if os.name == "nt" else "lean")
    out = RAMSEY_FILES / "lean-lex-preservation" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    progress("verify", 0, 1)
    print("1024 five-vertex colourings and K11,11", baseline(), flush=True)
    version = check(lean, ["--version"], env, out / "version.log")["output"]
    if f"version {VERSION}," not in version:
        raise ValueError(f"Unexpected Lean version: {version}")
    progress("verify", 1, 1)

    probe = ROOT / "CheckRamseyLexPreservation.lean"
    for source in [*(ROOT / f"{name}.lean" for name in MODULES), probe]:
        shutil.copyfile(source, out / source.name)
    with TemporaryDirectory() as scratch:
        env["LEAN_PATH"] = scratch
        progress("kernel", 0, 5)
        for step, module in enumerate(MODULES, 1):
            result = Path(scratch) / f"{module}.olean"
            check(lean, ["--root", ROOT, "-o", result, ROOT / f"{module}.lean"], env,
                  out / f"{module}.log")
            shutil.copyfile(result, out / result.name)
            progress("kernel", step, 5)
        imported = check(lean, ["--root", ROOT, probe], env, out / "kernel-controls.log")
        if any(f"'RamseyCNF.{name}'" not in imported["output"] for name in EXPORTS):
            raise ValueError("Missing preservation theorem")
        progress("kernel", 5, 5, imported_theorems=len(EXPORTS))

    progress("audit", 0, 1)
    archive = RAMSEY_FILES / "degree-ten-semantic-decoder" / DECODER_RUN
    catalog = json.loads((archive / "report.json").read_bytes())
    row = next(case for case in catalog["cases"] if case["range"] == RANGE)
    decoder = archive / row["decoder_file"]
    if sha(decoder) != row["decoder_sha256"]:
        raise ValueError("Archived decoder hash mismatch")
    result = audit(decoder, controls=True)
    report = {"lean_version": version, "resources": caps, "kernel": imported,
              "scope": "Generic kernel theorems with exact concrete action checks in Python.",
              "decoder_sha256": row["decoder_sha256"], "sign_order_control_rejected": True, **result}
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k:v for k,v in result.items() if k != "actions"}), flush=True)
    progress("audit", 1, 1, verified_actions=len(result["actions"]), verified_pairs=result["comparisons"])
