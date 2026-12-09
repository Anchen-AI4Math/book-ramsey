"""Prove a concrete archived eight-cycle leaf with the platform Lean kernel."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from exact.local_driver import check_pressure, restrict
from exact.lrat import replay, text_steps


ARCHIVE = Path.home() / ".local/share/openresearch/files/book-ramsey"
LEAF = ARCHIVE / "eight-cycle-outer/fecf4860-536f-4291-bed0-d6caed68fbef/lrat-example"
ROOT = Path(__file__).resolve().parents[1]
HASHES = {
    "formula.cnf": "c81ec7c0d3cb6b800666b831e35933df9edd4b49ec7238cf47dc60bac965fb93",
    "proof.lrat": "5082c19f97b701eb88d7f3d833d070568322182c29431c44d2f3c65f89b2c9bb",
}


def source():
    for name, expected in HASHES.items():
        if hashlib.sha256((LEAF / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Input hash changed: {name}")
    cnf, proof = LEAF / "formula.cnf", LEAF / "proof.lrat"
    summary = replay(cnf, proof)
    header, *rows = cnf.read_text(encoding="ascii").splitlines()
    assert header == "p cnf 128128 150"
    clauses = [[int(x) for x in row.split()] for row in rows]
    assert all(c[-1] == 0 and 0 not in c[:-1] for c in clauses)
    clauses = [c[:-1] for c in clauses]
    with proof.open(encoding="ascii") as stream:
        first, second, conflict = text_steps(stream)
    assert conflict == (153, (), [151, 152, 2])
    pivots = []
    blocks = []
    for index, derived, hints in (first, second):
        (unit,) = derived
        pivot = -unit
        targets = clauses[hints[-1] - 1]
        assert pivot > 0 and len(derived) == 1 and all(t > 0 for t in targets)
        assert [clauses[h - 1] for h in hints[:-1]] == [[-t, -pivot] for t in targets]
        blocks.append([t - 1 for t in targets])
        pivots.append(pivot)
    assert clauses[1] == pivots
    assert [first[0], second[0]] == [151, 152]
    def clause(row):
        literals = [f"({abs(x)-1}, {str(x > 0).lower()})" for x in row]
        return "[" + ", ".join(literals) + "]"

    text = (ROOT / "verification/eight_cycle_leaf_template.txt").read_text(encoding="utf8")
    assert first[2] == [*range(17, 84), 14] and second[2] == [*range(84, 151), 15]
    assert len(clauses) == 150
    middle = "[" + ",\n".join(clause(row) for row in clauses[2:13]) + "]"
    text = text.replace("HEAD_ROW", clause(clauses[0])).replace("LAST_ROW", clause(clauses[15]))
    text = text.replace("MIDDLE_ROWS", middle)
    for i in range(2):
        text = text.replace(f"VARIABLES_{i}", str(blocks[i]))
        text = text.replace(f"PIVOT_{i}", str(pivots[i] - 1))
    return text, summary


def run():
    caps = restrict(850, 540)
    print("local resources", caps, flush=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env.pop("ORX_RUN_ID", None)
    subprocess.run([sys.executable, "baseline.py"], cwd=ROOT, env=env, check=True)
    out = ARCHIVE / "lean-eight-cycle-leaf" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    lean = Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe"
    generated, summary = source()
    src = out / "ArchivedEightCycleLeaf.lean"
    src.write_bytes(generated.encode())
    print("archived formula and proof matched", summary, flush=True)
    print('::orx:: {"phase":"kernel","step":0,"of":2}', flush=True)
    with TemporaryDirectory() as temp:
        work = Path(temp)
        (work / src.name).write_bytes(src.read_bytes())
        env["LEAN_PATH"] = temp
        check = "import ArchivedEightCycleLeaf\nimport Std.Sat.CNF.Dimacs\n" + "".join(
            f"#print axioms ArchivedEightCycle.{name}\n" for name in ("archived_unsat", "without_choice_sat"))
        check += '#eval IO.FS.writeBinFile "roundtrip.cnf" ArchivedEightCycle.archived.dimacs.toUTF8\n'
        (work / "Check.lean").write_bytes(check.encode())
        for step, args in enumerate([["-o", "ArchivedEightCycleLeaf.olean", src.name], ["Check.lean"]], 1):
            check_pressure()
            result = subprocess.run([str(lean), "-j1", *args], cwd=work, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
            (out / f"stage-{step}.log").write_bytes(result.stdout)
            log = result.stdout.decode("utf8", errors="replace")
            print(log, flush=True)
            result.check_returncode()
            if "sorryAx" in log or "Lean.ofReduceBool" in log:
                raise ValueError("Unexpected axiom")
            if step == 2 and not all(name in log for name in ("archived_unsat", "without_choice_sat")):
                raise ValueError("Missing import results")
            print("::orx:: " + json.dumps(dict(phase="kernel", step=step, of=2)), flush=True)
        input_rows = (LEAF / "formula.cnf").read_text(encoding="ascii").splitlines()
        output_rows = (work / "roundtrip.cnf").read_text(encoding="ascii").splitlines()
        if input_rows[1:] != output_rows[1:]:
            raise ValueError("The Lean formula differs from the archived clause or literal order")
    record = dict(inputs=HASHES, source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),
                  platform="4.33.1", resources=caps, independently_imported=2,
                  archived_header=input_rows[0], emitted_header=output_rows[0], **summary)
    (out / "result.json").write_text(json.dumps(record, indent=2), encoding="utf8")
    print(json.dumps(record), flush=True)
