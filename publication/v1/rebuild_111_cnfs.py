"""Match the 19 archived 111-edge SAT leaves to regenerated CNFs."""

import argparse
from hashlib import file_digest
from io import BytesIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent / "rebuild-111"
ARCHIVE_SHA256 = "7f6294c9e2c3ef6b21c82b8e2aaac8c21569958962fb7ba6eb417e7abf957ca5"
EVIDENCE = "evidence/theory-certificates"
PATH_ROOT = f"{EVIDENCE}/three-low-sat"
PATH_INDEX = f"{PATH_ROOT}/32d7a342-a23a-41e5-b264-bde2f1f84596/path-coverage.json"
CYCLE_ROOT = f"{EVIDENCE}/three-low-cycles/ce90a628-a1b9-42a5-8326-84f108415bc0"
COMMON = ("verifier.py", "exact/general.py", "exact/local_driver.py",
          "exact/lrat.py", "exact/page_cnf.py")
PATH_CELLS = {(1, None), *((2, i) for i in range(1, 9))}


def digest(stream):
    return file_digest(stream, "sha256").hexdigest()


def check_pair(archive, prefix, row, rebuilt):
    for name, expected in (("formula.cnf", row["cnf_sha256"]),
                           ("proof.lrat", row["proof_sha256"])):
        with archive.open(f"{prefix}{name}") as handle:
            if digest(handle) != expected:
                raise ValueError(f"Archived {prefix}{name} has a different digest")
    with rebuilt.open("rb") as handle:
        if digest(handle) != row["cnf_sha256"]:
            raise ValueError(f"Regenerated formula differs for {prefix or row['orbit']}")


def check_paths(archive, rebuilt):
    from theory import three_low_sat as path

    options = json.loads((HERE / "path-options.json").read_text(encoding="utf-8-sig"))
    indexed = {(r["case"], r["subcase"], r["run"]): r for r in options}
    saved = json.loads(archive.read(PATH_INDEX))["certificates"]
    assert len(saved) == len(indexed) == len(options) == len(PATH_CELLS)
    assert {(r["case"], r["subcase"]) for r in saved} == PATH_CELLS
    cases = {case["index"]: case for case in path.read_cases()}
    for row in saved:
        number, subcase, run = row["case"], row["subcase"], row["run"]
        case = cases[number]
        flags = indexed[number, subcase, run]
        split = path.representatives(case)[subcase - 1] if subcase is not None else None
        formula, _ = path.case_instance(case, forbid_k4=flags["forbid_k4"], split=split,
                                        path_symmetry=flags["path_symmetry"])
        formula.write(rebuilt)
        name = f"case-{number:02d}"
        if subcase is not None:
            name += f"-subcase-{subcase:02d}"
        check_pair(archive, f"{PATH_ROOT}/{run}/{name}/", row, rebuilt)
        print(f"{name}: {row['cnf_sha256']}", flush=True)


def check_cycles(archive, rebuilt):
    from theory import six_cycles as cycle

    classes = cycle.patterns()
    assert json.loads(json.dumps(classes)) == json.loads(archive.read(f"{CYCLE_ROOT}/orbits.json"))
    rows = json.loads(archive.read(f"{CYCLE_ROOT}/manifest.json"))["cases"]
    assert len(rows) == len(classes) == 10
    assert {r["orbit"] for r in rows} == set(range(10))
    for row in rows:
        index = row["orbit"]
        assert row["status"] == "UNSAT" and list(classes[index][0]) == row["first_cycle"]
        formula, _ = cycle.instance(classes, index)
        formula.write(rebuilt)
        with ZipFile(BytesIO(archive.read(f"{CYCLE_ROOT}/orbit-{index}.zip"))) as leaf:
            check_pair(leaf, "", row, rebuilt)
        print(f"six-cycle orbit {index}: {row['cnf_sha256']}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="Pinned order25-evidence.zip")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Enable Python assertions")
    with args.archive.open("rb") as handle:
        if digest(handle) != ARCHIVE_SHA256:
            parser.error("Archive SHA-256 differs from the V1 evidence archive")
    sys.dont_write_bytecode = True
    with ZipFile(args.archive) as archive, TemporaryDirectory() as scratch:
        package = Path(scratch)
        for name in COMMON:
            archive.extract(f"source/nine/{name}", package)
        sys.path[:0] = [str(HERE / "source"), str(package / "source" / "nine")]
        from exact.local_driver import restrict

        print("Replay resources", restrict(memory_mib=320, minimum_mib=160), flush=True)
        rebuilt = package / "regenerated.cnf"
        check_paths(archive, rebuilt)
        check_cycles(archive, rebuilt)
    print("Matched 19 CNFs and paired LRAT digests. Use replay.py nine to check the LRAT proof steps.")


if __name__ == "__main__":
    main()
