"""Run a local CaDiCaL executable and retain the exact formula, trace and model."""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

from .cyclic import triangle_score, write_json
from .general import controls, instance
from .local_driver import RESERVE, free_bytes, restrict
from .lrat import replay


def solver_path(explicit=None):
    if explicit:
        return Path(explicit).resolve(strict=True)
    installed = shutil.which("cadical")
    if installed:
        return Path(installed)
    name = "cadical.exe" if os.name == "nt" else "cadical"
    for toolchain in sorted((Path.home() / ".elan/toolchains").glob("*"), reverse=True):
        candidate = toolchain / "bin" / name
        if candidate.is_file():
            return candidate
    raise FileNotFoundError("Supply a local CaDiCaL executable with --solver")


def digest(path):
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 16), b""):
            result.update(block)
    return result.hexdigest()


def solve_formula(directory, solver, formula, seed, conflicts, seconds, check_proof=True):
    directory.mkdir(parents=True, exist_ok=True)
    if any(directory.iterdir()):
        raise FileExistsError(f"Choose a fresh solve directory: {directory}")
    cnf = directory / "general.cnf"
    trace = directory / "trace.lrat"
    solution = directory / "solution.txt"
    log = directory / "solver.log"
    formula.write(cnf)
    args = [str(solver), "--plain", "--lrat", "--no-binary", "--no-colors",
            f"--seed={seed}", "-c", str(conflicts), "-w", str(solution), str(cnf), str(trace)]
    start = time.monotonic()
    stop, available_min = None, free_bytes()
    if available_min < RESERVE:
        raise RuntimeError("Insufficient available physical memory to launch CaDiCaL")
    inherited_cpus = getattr(os, "process_cpu_count", os.cpu_count)()
    with log.open("wb") as output:
        child = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=output, stderr=subprocess.STDOUT)
        try:
            while True:
                try:
                    code = child.wait(timeout=0.5)
                    break
                except subprocess.TimeoutExpired:
                    free = free_bytes()
                    available_min = min(available_min, free)
                    if free < RESERVE:
                        stop = "system-memory reserve"
                    elif time.monotonic() - start >= seconds:
                        stop = "wall-clock limit"
                    elif trace.exists() and trace.stat().st_size >= 96 * (1 << 20):
                        stop = "proof-output limit"
                    if stop:
                        child.kill()
                        code = child.wait()
                        break
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()
    elapsed = time.monotonic() - start
    lines = log.read_text(encoding="utf-8", errors="replace").splitlines()
    solution_lines = solution.read_text().splitlines() if solution.is_file() else []
    statuses = {line.strip() for line in lines + solution_lines
                if line.startswith("s ") or line.strip() == "c UNKNOWN"}
    stats = {}
    for line in lines:
        match = re.match(r"^c\s*(conflicts|decisions|propagations|restarts):\s*([\d,]+)", line)
        if match:
            stats[match[1]] = int(match[2].replace(",", ""))
    values = None
    manifest = {
        "variables": formula.variables, "clauses": len(formula.clauses),
        "seed": seed, "command": args, "inherited_logical_cpus": inherited_cpus,
        "conflict_limit": conflicts, "seconds_limit": seconds, "elapsed_seconds": round(elapsed, 3),
        "minimum_observed_available_mib": available_min // (1 << 20), "exit_code": code,
        "solver_version": subprocess.check_output([solver, "--version"], text=True).strip(),
        "solver_sha256": digest(solver), "cnf_sha256": digest(cnf), "stats": stats}
    if stop or code == 0:
        if not stop and not statuses.intersection({"s UNKNOWN", "c UNKNOWN"}):
            raise RuntimeError(f"Unexpected solver output: {lines[-5:]}")
        manifest.update(status="UNKNOWN", stop_reason=stop or "conflict limit", certified_unsat=0)
    elif code == 10 and "s SATISFIABLE" in statuses:
        values = set()
        for line in solution_lines:
            if line.startswith("v "):
                values.update(int(word) for word in line.split()[1:] if word != "0")
        if any(-lit in values for lit in values) or not all(
                any(lit in values for lit in clause) for clause in formula.clauses):
            raise ValueError("Returned assignment does not satisfy the complete input CNF")
        manifest["status"] = "SAT"
    elif code == 20 and "s UNSATISFIABLE" in statuses:
        del formula
        manifest["status"] = "UNSAT"
        manifest["certified_unsat"] = 0
        if check_proof:
            try:
                manifest["replay"] = replay(cnf, trace)
                manifest["certified_unsat"] = 1
            except ValueError as error:
                manifest["replay_issue"] = str(error)
    else:
        raise RuntimeError(f"CaDiCaL exited with {code}: {lines[-8:]}")
    if trace.is_file():
        manifest.update(trace_bytes=trace.stat().st_size, trace_sha256=digest(trace))
    return manifest, values


def solve(directory, solver, n, red, blue, seed, conflicts, seconds):
    formula, edges = instance(n, red, blue)
    manifest, values = solve_formula(directory, solver, formula, seed, conflicts, seconds)
    manifest.update(n=n, red=red, blue=blue, edge_variables=len(edges),
                    lex="all pair transpositions",
                    degree_cut=12 if n >= 23 and (red, blue) == (3, 10) else None)
    if values is not None:
        graph = {"n": n, "red_edges": [list(e) for i, e in enumerate(edges, 1) if i in values]}
        if triangle_score(graph, red, blue) != (0, 0):
            raise ValueError("Decoded edge coloring fails independent triangle enumeration")
        write_json(directory / "witness.json", graph)
        manifest["witness_sha256"] = digest(directory / "witness.json")
    write_json(directory / "result.json", manifest)
    return manifest


def native_controls(solver):
    summary = controls()
    with tempfile.TemporaryDirectory() as temp:
        for n, expected in [(5, "SAT"), (6, "UNSAT")]:
            result = solve(Path(temp) / f"n{n}", solver, n, 1, 1, 310, 10000, 20)
            if result["status"] != expected:
                raise ValueError(f"R(3,3) order {n}: {result}")
            if expected == "UNSAT" and not result["certified_unsat"]:
                raise ValueError(f"Six-vertex LRAT failed independent replay: {result}")
            summary[f"R33_n{n}"] = expected
        limited = solve(Path(temp) / "limited", solver, 6, 1, 1, 310, 0, 20)
        if limited["status"] != "UNKNOWN" or limited["certified_unsat"]:
            raise ValueError("A truncated search was misreported")
        summary["zero_conflict_control"] = "UNKNOWN"
    return summary


def run():
    solver = solver_path()
    print("Encoding controls", json.dumps(native_controls(solver)), flush=True)
    root = Path.home() / ".local/share/openresearch/files/book-ramsey/general-sat-25"
    out = root / os.environ["ORX_RUN_ID"]
    print('::orx:: {"phase":"solve","step":0,"of":1}', flush=True)
    result = solve(out, solver, 25, 3, 10, 20261209, 30000, 150)
    print("General SAT", json.dumps(result, sort_keys=True), flush=True)
    print("::orx:: " + json.dumps({"phase": "solve", "step": 1, "of": 1, "m": {
        "found_witness": int(result["status"] == "SAT"), "certified_unsat": result.get("certified_unsat", 0),
        "variables": result["variables"], "clauses": result["clauses"],
        "conflicts": result["stats"].get("conflicts", 0)}}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--n", type=int, default=25)
    parser.add_argument("--red", type=int, default=3)
    parser.add_argument("--blue", type=int, default=10)
    parser.add_argument("--seed", type=int, default=20261209)
    parser.add_argument("--conflicts", type=int, default=30000)
    parser.add_argument("--seconds", type=float, default=150)
    args = parser.parse_args()
    if not args.self_test and args.out is None:
        parser.error("--out is required for a search")
    print(restrict(memory_mib=512, minimum_mib=192), flush=True)
    solver = solver_path(args.solver)
    print("Encoding controls", native_controls(solver), flush=True)
    if not args.self_test:
        print(json.dumps(solve(args.out.resolve(), solver, args.n, args.red, args.blue,
                               args.seed, args.conflicts, args.seconds), sort_keys=True))
