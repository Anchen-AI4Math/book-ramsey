"""Bounded, resumable Linux build for the project imports of a Lean module.

From lean/, run lake env python3 verify_closure.py AuditRamseyExact in a fresh
checkout with the pinned dependencies installed. Only resume your own build
in the same directory. This scheduler is not a certificate verifier.
"""
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

OUT = Path(".lake/build/lib/lean")
LOG = Path(".lake/replay")
# Project sources use one import per line and unquoted ASCII module names.
IMPORTS = re.compile(rb"(?m)^\s*(?:(?:public|private|meta) +)*import +(?:all +)?([A-Za-z0-9_.]+)")
JOBS = int(os.getenv("REPLAY_JOBS", "8"))
LIMIT = int(os.getenv("REPLAY_TIMEOUT", "7200"))
BUDGET = int(os.getenv("REPLAY_BUDGET", "143"))


def source(name):
    return Path(name.replace(".", "/") + ".lean")


def obj(name):
    return OUT / source(name).with_suffix(".olean")


def mark(name):
    return LOG / (name + ".ok")


def closure(roots):
    deps, keys, sizes = {}, {}, {}

    def visit(name):
        if name in keys:
            return
        if name in deps:
            raise ValueError(f"import cycle at {name}")
        data = source(name).read_bytes()
        sizes[name] = len(data)
        imports = {x.decode() for x in IMPORTS.findall(data)}
        deps[name] = {d for d in imports if source(d).is_file()}
        h = hashlib.sha256(data)
        for d in sorted(deps[name]):
            visit(d)
            h.update(keys[d].encode())
        keys[name] = h.hexdigest()

    for root in roots:
        visit(root)
    return deps, keys, sizes


def save(path, info):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(info) + "\n")
    tmp.replace(path)


def init():
    os.environ["LEAN_NUM_THREADS"] = "1"
    OUT.mkdir(exist_ok=True, parents=True)
    LOG.mkdir(exist_ok=True, parents=True)
    old_path = os.environ.get("LEAN_PATH", "")
    os.environ["LEAN_PATH"] = os.pathsep.join(filter(None, (str(OUT.resolve()), old_path)))
    config = {p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
              for p in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")}
    config["lean"] = subprocess.check_output(["lean", "--version"], text=True).strip()
    path = LOG / "config.json"
    if path.exists():
        if json.loads(path.read_text()) != config:
            sys.exit("Build configuration changed. Start in a clean checkout.")
    elif any(LOG.glob("*.ok")):
        sys.exit("Unversioned checkpoints. Start in a clean checkout.")
    else:
        save(path, config)
    print(config["lean"])


# One wrapper per child gives per-invocation peak RSS in KiB on Linux.
MEASURE = """import resource, subprocess, sys
p = subprocess.run(sys.argv[1:], stdout=sys.stderr)
print(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
sys.exit(p.returncode)
"""


def build(name, key):
    obj(name).parent.mkdir(exist_ok=True, parents=True)
    mark(name).unlink(missing_ok=True)
    start = time.monotonic()
    cmd = [sys.executable, "-c", MEASURE, "timeout", "-k", "15", str(LIMIT),
           "lean", "-s65536", "-o", str(obj(name)), str(source(name))]
    with (LOG / (name + ".out")).open("w") as f:
        p = subprocess.run(cmd, stderr=f, stdout=subprocess.PIPE, text=True)
    info = dict(module=name, sha=key, rc=p.returncode,
                seconds=round(time.monotonic() - start, 2), rss=p.stdout.strip())
    print(json.dumps(info), flush=True)
    if p.returncode == 0:
        save(mark(name), info)
    return p.returncode


def main(roots):
    if not roots or any(not re.fullmatch(r"\w+(\.\w+)*", name) for name in roots):
        sys.exit("Usage: lake env python3 verify_closure.py <module> ...")
    if min(JOBS, LIMIT, BUDGET) <= 0:
        sys.exit("REPLAY_JOBS, REPLAY_TIMEOUT and REPLAY_BUDGET must be positive")
    deps, keys, sizes = closure(roots)
    init()
    print(time.strftime("%FT%T"), "modules", len(deps), "source bytes", sum(sizes.values()),
          "limit", LIMIT, "jobs", JOBS, "budget", BUDGET, flush=True)
    done = set()
    for name in keys:
        if deps[name] <= done and mark(name).exists() and obj(name).exists():
            info = json.loads(mark(name).read_text())
            if info["rc"] == 0 and info["sha"] == keys[name]:
                done.add(name)
    remaining = set(deps) - done
    print("resumed", len(done), "pending", len(remaining), flush=True)
    depth = dict.fromkeys(deps, 0)
    for name in reversed(keys):
        for d in deps[name]:
            depth[d] = max(depth[d], depth[name] + 1)

    def weight(m):
        # Scheduling estimates, not a hard bound on process or aggregate RSS.
        if "PathAC" in m:
            return 14
        if "SevenLow.Case" in m or "112" in m:
            return 10
        return 8 if sizes[m] > 150000 else 5

    if any(weight(m) > BUDGET for m in remaining):
        sys.exit("Increase REPLAY_BUDGET to fit the largest individual task")
    active, failed = {}, set()
    with cf.ThreadPoolExecutor(JOBS) as pool:
        while remaining or active:
            free = BUDGET - sum(map(weight, active.values()))
            ready = [m for m in remaining if deps[m] <= done]
            for m in sorted(ready, key=lambda n: (-depth[n], -sizes[n], n)):
                if len(active) >= JOBS:
                    break
                if weight(m) > free:
                    continue
                remaining.remove(m)
                active[pool.submit(build, m, keys[m])] = m
                free -= weight(m)
            if not active:
                break
            for future in cf.wait(active, return_when=cf.FIRST_COMPLETED)[0]:
                m = active.pop(future)
                (failed if future.result() else done).add(m)
    print(time.strftime("%FT%T"), "verified", len(done), "failed", sorted(failed),
          "blocked", len(remaining), flush=True)
    return int(len(done) != len(deps))


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
