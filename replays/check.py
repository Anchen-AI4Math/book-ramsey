"""Reproduce the Leaps in Bounds author check. Run from a clean proof checkout."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
STATEMENT = "LeapsInBounds.Statements.BookRamsey"
TARGET = "LeapsInBounds.Proofs.Book310.Solution"
REQUEST = "replays/book-ramsey-3-10.json"
CHECKER = "replays/check_lean.lean"
HASHES = {
    CHECKER: "671b5b0594e0d254be960607d185eff8048f878e5aa616d1b549fec0649978dd",
    REQUEST: "a9778b2de14049b320dfa98ce724ba81fcaf9b5ee7606985a932aa1be1dd8d52",
    "LeapsInBounds/Statements/BookRamsey.lean": "87cf3ad22d72aa0a2a4a6662fce2a87c7df1beddf9c5410cf60147b286d3890f",
    "lake-manifest.json": "781b6144b656b4d750ad19186fdeb8d36dd10768e2d7cb9a85cf326a0b81a621",
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def inputs():
    for name, expected in HASHES.items():
        value = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        require(value == expected, f"Unexpected bytes in {name} (use LF line endings)")
    inventory = (ROOT / "replays/inputs.sha256").read_text().splitlines()
    require(len(inventory) == 1139, "Incomplete input manifest")
    for line in inventory:
        digest, name = line.split("  ", 1)
        path = ROOT / name
        require(not path.is_symlink() and ROOT in path.resolve().parents, name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Input changed: {name}")
    print("Input manifest, platform checker, statement and request verified.", flush=True)


def scope(text):
    modules = set(text.splitlines())
    project = {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".")
               for p in (ROOT / "LeapsInBounds").rglob("*.lean")}
    require(STATEMENT in project and TARGET in project and len(project) == 1128, "Unexpected project scope")
    require(all(n.startswith("LeapsInBounds.Proofs.") for n in project - {STATEMENT}),
            "Local module outside the replay prefix")
    loaded = {n for n in modules if n.startswith("LeapsInBounds.")}
    require(loaded == project, f"Module mismatch: {sorted(loaded ^ project)[:5]}")
    libraries = {"Aesop", "Batteries", "ImportGraph", "Init", "Lake", "Lean", "LeanSearchClient",
                 "Mathlib", "Plausible", "ProofWidgets", "Qq", "Std"}
    unexpected = {n for n in modules - project if n.split(".")[0] not in libraries}
    require(not unexpected, f"Unexpected imports: {sorted(unexpected)[:5]}")
    print(f"{len(project)-1} proof modules and the trusted BookRamsey statement.", flush=True)


def verdict(text):
    # The upstream checker can return exit zero even when checking fails.
    errors = json.loads(text)
    expected = {"book-ramsey-3-10-upper-24": ("Upper", "24"),
                "book-ramsey-3-10-lower-26": ("Lower", "26")}
    require(isinstance(errors, dict) and set(errors) == set(expected), "Unexpected failure set")
    for name, (bound, order) in expected.items():
        message = errors[name]
        actual, sep, wanted = message.rpartition(", not ")
        require(sep and "has type" in actual and f"Review.book{bound}" in actual
                and f"{bound}Bound" in wanted and order in wanted,
                f"Expected a statement mismatch for {name}, got {message}")
    print("UpperBound 3 10 25 and LowerBound 3 10 25 passed. Both type controls failed as expected.")


def run(args, seconds, threads, capture=False):
    start = time.monotonic()
    print("Running", *args, flush=True)
    result = subprocess.run(["timeout", "-k", "40", str(seconds), *args], cwd=ROOT,
                            env={**os.environ, "LEAN_NUM_THREADS": str(threads)},
                            stdout=subprocess.PIPE if capture else None,
                            encoding="utf-8", check=True)
    print(f"Elapsed {time.monotonic() - start:.2f} s", flush=True)
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs-only", action="store_true",
                        help="Only inspect pinned inputs. Does not check any theorem.")
    parser.add_argument("--replay-seconds", type=int, default=172800,
                        help="Kernel replay time limit in seconds (default 172800, i.e. 48 h)")
    opts = parser.parse_args()
    if opts.replay_seconds < 1:
        parser.error("--replay-seconds must be positive")
    inputs()
    if opts.inputs_only:
        return
    version = run(["lean", "--version"], 120, 1, True)
    print(version.strip(), flush=True)
    require("version 4.36.0," in version, "Lean 4.36.0 required")
    run(["lake", "build", f"+{TARGET}:olean"], 21600, 12)
    scope(run(["lake", "env", "lean", "--run", "replays/modules.lean"], 300, 1, True))
    result = run(["lake", "env", "lean", "-s65536", "--run", CHECKER, REQUEST], opts.replay_seconds, 8, True)
    print(result, flush=True)
    inputs()
    verdict(result)


if __name__ == "__main__":
    main()
