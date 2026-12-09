"""Compile the graph-to-page-CNF bridge against the pinned local platform build."""

import json
from itertools import islice
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from baseline import baseline
from exact.local_driver import restrict
from verification.canonical_graph_atoms import MODULES, audit
from verification.lean_cnf_bridge import ROOT, VERSION, check, progress
from verification.lean_lrat_ranges import RAMSEY_FILES, sha
from verification.lean_numbered_tape import DECODER_RUN, RANGE


PLATFORM_SOURCES = {
    "LeapsInBounds/Proofs/BookRamseyCover.lean": "cf1cbaab4361d05f232cac07ae3b5cad7bd300fc713540be2367573e25fa05de",
    "LeapsInBounds/Proofs/BookRamseyPageCaps.lean": "819eb9745a4dd1617e4b5e255f3fdb4cbf4d63dbe16b1e8765a72a258cc48c33",
    "LeapsInBounds/Statements/BookRamsey.lean": "87cf3ad22d72aa0a2a4a6662fce2a87c7df1beddf9c5410cf60147b286d3890f",
    "lake-manifest.json": "fa93cca2cbdcc57897103dfcf079bea3ff922a4e521ea40489f172d3e4e12112",
}
THEOREMS = ("colorAdj_iff", "pageCount_eq_common", "pageCount_zero_of_color_mismatch",
            "red_page_condition", "blue_page_condition")
ROOT_THEOREMS = ("compl_comap_equiv", "pageCaps_relabel", "fixedRoot_relabel", "root_unit_condition")
DIRECT_RUN = "fb1cade5-3809-4ec7-94b6-5634ea8cf5ed"
DIRECT_CNF_SHA = "5b612543a28eb6f0e00677920e2d7bbac666dbd6e50115fa224a623ccb017482"


def platform_root():
    configured = os.environ.get("RAMSEY_PLATFORM_LEAN")
    if configured:
        return Path(configured)
    return RAMSEY_FILES.parents[2] / "worktrees" / "9b55c058-c898-4a65-8c70-eac2086b68f8" / (
        "chat_ef3fdd0b-f47d-40b7-be3a-88a82b1bc617") / "lean"


def imports(platform):
    library = platform / ".lake" / "build" / "lib" / "lean"
    packages = platform / ".lake" / "packages"
    if not (library / "LeapsInBounds/Proofs/BookRamseyCover.olean").is_file():
        raise ValueError(f"Cached platform build missing under {platform}")
    for rel, wanted in PLATFORM_SOURCES.items():
        if sha(platform / rel) != wanted:
            raise ValueError(f"Platform source differs from the pinned input: {rel}")
    libraries = [library]
    for package in sorted(packages.iterdir()):
        package_lib = package / ".lake" / "build" / "lib" / "lean"
        if package_lib.is_dir():
            libraries.append(package_lib)
    return libraries


def archived_root_units():
    cnf = RAMSEY_FILES / "direct-book-only-c8" / DIRECT_RUN / "profile-02" / "formula.cnf"
    if sha(cnf) != DIRECT_CNF_SHA:
        raise ValueError("Archived direct formula hash mismatch")
    with cnf.open("rb") as stream:
        if next(stream) != b"p cnf 71864 165183\n":
            raise ValueError("Unexpected direct formula dimensions")
        rows = [list(map(int, line.split())) for line in islice(stream, 148600, 148669)]
    if len(rows) != 69 or any(len(row) != 2 or row[1] != 0 for row in rows):
        raise ValueError("Unexpected archived root unit block")
    return [row[0] for row in rows]


def run(*, root=False):
    caps = restrict(memory_mib=2000, minimum_mib=1900, concurrent_jobs=1 if root else 2)
    print("local caps", json.dumps(caps), flush=True)
    out = RAMSEY_FILES / ("platform-root-units" if root else "platform-page-counters") / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True, exist_ok=False)
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    lean = elan / "toolchains" / f"leanprover--lean4---v{VERSION}" / "bin" / (
        "lean.exe" if os.name == "nt" else "lean")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    progress("verify", 0, 1)
    print("1024 five-vertex colourings and K11,11", baseline(), flush=True)
    version = check(lean, ["--version"], env, out / "version.log")["output"]
    if f"version {VERSION}," not in version:
        raise ValueError(f"Unexpected Lean version: {version}")
    libraries = imports(platform_root())
    progress("verify", 1, 1)

    progress("audit", 0, 1)
    modules = [*MODULES, "RamseyPlatformPageCounters"]
    if root:
        units = archived_root_units()
        audited = {"root_units": len(units)}
        archive_sha = DIRECT_CNF_SHA
        progress("audit", 1, 1, archived_root_units=len(units))
        modules.append("RamseyPlatformRoot")
        probe = ROOT / "CheckRamseyPlatformRoot.lean"
        namespace, theorems = "PlatformRoot", ROOT_THEOREMS + ("archive_root_units",)
    else:
        archive = RAMSEY_FILES / "degree-ten-semantic-decoder" / DECODER_RUN
        catalog = json.loads((archive / "report.json").read_bytes())
        row = next(case for case in catalog["cases"] if case["range"] == RANGE)
        decoder = archive / row["decoder_file"]
        archive_sha = row["decoder_sha256"]
        if sha(decoder) != archive_sha:
            raise ValueError("Archived decoder hash mismatch")
        audited = audit(decoder)["matched_input_blocks"]
        progress("audit", 1, 1, archived_page_blocks=audited["red_pages"] + audited["blue_pages"])
        probe = ROOT / "CheckRamseyPlatformPageCounters.lean"
        namespace, theorems = "PlatformPages", THEOREMS

    for f in (ROOT / f"{name}.lean" for name in modules):
        shutil.copyfile(f, out / f.name)
    probe_text = probe.read_text(encoding="utf-8")
    if root:
        probe_text += ("\npublic section\nnamespace RamseyCNF.PlatformRoot\n"
                       f"theorem archive_root_units : rootUnits.map unitDimacs = {units} := by decide +kernel\n"
                       "#print axioms archive_root_units\nend RamseyCNF.PlatformRoot\nend\n")
    probe = out / probe.name
    probe.write_text(probe_text, encoding="utf-8")
    with TemporaryDirectory() as scratch:
        env["LEAN_PATH"] = os.pathsep.join(map(str, [Path(scratch), *libraries]))
        total = len(modules) + 1
        progress("kernel", 0, total)
        for step, module in enumerate(modules, 1):
            result = Path(scratch) / f"{module}.olean"
            check(lean, ["--root", ROOT, "-o", result, ROOT / f"{module}.lean"], env,
                  out / f"{module}.log")
            progress("kernel", step, total)
        imported = check(lean, ["--root", out, "-o", Path(scratch) / f"{probe.stem}.olean", probe],
                         env, out / "kernel-controls.log")
        missing = [name for name in theorems if f"'RamseyCNF.{namespace}.{name}'" not in imported["output"]]
        if missing:
            raise ValueError(f"Missing platform graph theorem exports: {', '.join(missing)}")
        for result in Path(scratch).glob("*.olean*"):
            shutil.copyfile(result, out / result.name)
    report = {"resources": caps, "lean": version, "platform_sources": PLATFORM_SOURCES,
              "input_sha256": archive_sha, "kernel": imported, "archive_input_counts": audited,
              "scope": "Fixed root units and preservation of PageCaps under relabeling." if root else
              "Both PageCaps imply the canonical page counter conditions on Fin n.",
              "order_25_examples": 4 if root else 2}
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report), flush=True)
    progress("kernel", total, total, imported_theorems=len(theorems))
