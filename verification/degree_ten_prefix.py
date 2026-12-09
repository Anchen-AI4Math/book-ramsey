"""Factor six archived DIMACS inputs and emit the numbered interval tails as Lean data."""

from hashlib import sha256
from itertools import islice
import gzip
import json
from math import comb
import os
from pathlib import Path
import shutil

from baseline import baseline
from exact.local_driver import check_pressure, restrict
from verification.kernel_certificate_bridge import SOURCE_RANGES, SOURCE_RANGES_SHA, VERSION, read_axioms
from verification.lean_lrat_ranges import RAMSEY_FILES, execute, sha
from verification.numbered_counter_rows import numbered_archive, numbered_leaf


DECODE_RUN = "8e465f8e-c962-4f28-b341-57077eada440"
CUTOFF = 94932
COMMON = 232906
INTERVALS = [(1, 4), (5, 9), (10, 12), (13, 15), (16, 20), (21, 25)]
DEPS = ["BookRamseyCertificate", "RamseyCNFBridge", "RamseyStructuralCNF", "RamseyLexIntervalCNF"]


def check(test, message):
    if not test:
        raise ValueError(message)


def prefix_counts():
    def sizes(n, k):
        a = sum(min(i, k) for i in range(1, n))
        return a, 2*a+n-2*k

    rp, bp = sizes(23, 2), sizes(23, 9)
    p, q, b = sizes(24, 10), sizes(24, 17), sizes(13, 9)
    page_rows = comb(25, 2)*(rp[1]+bp[1])
    triangle_rows = 8*comb(25, 3)
    fixed_rows = comb(10, 2)+24
    outside = comb(14, 2)
    additional = [24*(p[1]+q[1]), 14*b[1], outside*(3*22-2)]
    fixed_boundary = triangle_rows+page_rows+fixed_rows
    variables = (comb(25, 2)+2*comb(25, 3)+comb(25, 2)*(rp[0]+bp[0])
                 +24*(p[0]+q[0])+14*b[0]+outside*21)
    return {"triangle":triangle_rows, "pages":page_rows, "fixed_units":fixed_rows,
            "after_fixed_units":fixed_boundary, "degree_counters":additional[0],
            "outside_blue":additional[1], "outside_lex":additional[2],
            "after_outside_lex":fixed_boundary+sum(additional), "variables_at_outside_lex":variables}


def lean_leaf(out, i, keys, suffix):
    name = f"DegreeTenSuffix{i}"
    common = ["open Std.Sat", "open LeapsInBounds.BookRamsey.DegreeTenRange",
              "namespace " + name, "set_option maxRecDepth 8192", "set_option maxHeartbeats 8000000"]

    def emit(module, imports, declarations):
        source = ["import " + dep for dep in imports] + common + declarations + ["end " + name, ""]
        (out / (module + ".lean")).write_text("\n".join(source), encoding="utf8")

    key_parts = []
    data = []
    for pos in range(0, len(keys), 24):
        label = f"keys{pos//24}"
        data.append(f"def {label} : Array Key := #[" + ",\n".join(keys[pos:pos+24]) + "]")
        key_parts.append(label)
    data.append("def keys : Array Key := " + " ++ ".join(key_parts))

    offsets = list(range(0, len(suffix), 32))
    for j, offset in enumerate(offsets):
        rows = ["[" + ",".join(f"({abs(v)-1},{str(v>0).lower()})" for v in row) + "]"
                for row in suffix[offset:offset+32]]
        data.append(f"def rows{j} : List (CNF.Clause Nat) := [\n" + ",\n".join(rows) + "]")
    data.append(f"def tail{len(offsets)} : List (CNF.Clause Nat) := []")
    for j in reversed(range(len(offsets))):
        data.append(f"def tail{j} := rows{j} ++ tail{j+1}")
    data.append("def clauses := tail0")
    emit(name+"Data", ["DegreeTenSharedPrefix"], data)

    goal = f"(template ({i} : Fin 6))"
    parts = []
    for group in range(0, len(offsets), 4):
        module = f"{name}Part{group//4:02d}"
        proofs = []
        for j in range(group, min(group+4,len(offsets))):
            off = offsets[j]
            size = min(32, len(suffix)-off)
            proofs.append(f"theorem block{j} : mapped keys rows{j} = "
                          f"({goal}.drop {off}).take {size} := by rfl")
        emit(module, [name+"Data"], proofs)
        parts.append(module)

    proofs = [f"private theorem rest{len(offsets)} : mapped keys tail{len(offsets)} = "
              f"{goal}.drop {len(suffix)} := by rfl"]
    for j in reversed(range(len(offsets))):
        off = offsets[j]
        size = min(32, len(suffix)-off)
        proofs.extend([f"private theorem rest{j} : mapped keys tail{j} = {goal}.drop {off} :=",
                       f"  mapped_append_slice keys rows{j} tail{j+1} {goal} {off} {size} block{j} rest{j+1}"])
    proofs.extend([f"theorem decoded : mapped keys clauses = {goal} := by",
                   "  simpa only [clauses, List.drop_zero] using rest0", "#print axioms decoded"])
    emit(name, parts, proofs)
    return name


def aggregate(out, names):
    name = "DegreeTenArchivedRanges"
    src = ["import " + x for x in names]
    src += ["open Std.Sat", "open LeapsInBounds.BookRamsey.DegreeTenRange", "namespace " + name]
    for field, ty in [("keys", "Array Key"), ("clauses", "List (CNF.Clause Nat)")]:
        src.append(f"def {field} : Fin 6 → {ty}")
        src.extend(f"  | {i if i<5 else '_'} => {leaf}.{field}" for i,leaf in enumerate(names))
    src += ["theorem decoded (i : Fin 6) : mapped (keys i) (clauses i) = template i := by",
            "  have allCases : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide",
            "  rcases allCases i with h | h | h | h | h | h"]
    src.extend("  · subst i; simpa only [keys, clauses] using " + leaf + ".decoded" for leaf in names)
    src += ["theorem archived_common_unsat (common : CNF Nat)",
            "    (old : ∀ v, common.VarMem v → v < cutoff)",
            "    (refuted : ∀ i, (common ++ (⟨(clauses i).toArray⟩ : CNF Nat)).Unsat) : common.Unsat :=",
            "  common_unsat_of_six common keys clauses old decoded refuted",
            "#print axioms archived_common_unsat", "end " + name, ""]
    (out/(name+".lean")).write_text("\n".join(src), encoding="utf8")
    return name


def compact_hash(data):
    return sha256(json.dumps(data,separators=(",",":")).encode("ascii")).hexdigest()


def prepare(data, out, *, by_position=False):
    decode_dir = data/"degree-ten-semantic-decoder"/DECODE_RUN
    desc = json.loads((decode_dir/"report.json").read_bytes())["cases"]
    check(sha(SOURCE_RANGES) == SOURCE_RANGES_SHA, "Changed independently replayed CNF inventory")
    originals = json.loads(SOURCE_RANGES.read_bytes())["leaves"]
    check([tuple(r["range"]) for r in desc] == INTERVALS, "Wrong interval order")
    root_counts = prefix_counts()
    check((root_counts["after_fixed_units"],root_counts["after_outside_lex"],
           root_counts["variables_at_outside_lex"]) == (148669,177415,79879), "Prefix count drift")
    common = None
    reports, names, first_suffixes = [], [], []
    for i, (rec, old) in enumerate(zip(desc,originals,strict=True)):
        check_pressure()
        lo, hi = INTERVALS[i]
        folder = data/"all-ten-pages"/rec["source_run"]/f"count-{lo:02d}-{hi:02d}"
        decoder = decode_dir/rec["decoder_file"]
        cnf = folder/"formula.cnf"
        check(sha(cnf) == rec["cnf_sha256"] == old["cnf_sha256"] and
              sha(decoder) == rec["decoder_sha256"], "CNF or semantic dictionary changed")
        with cnf.open("rb") as file:
            header = file.readline()
            check(header==f"p cnf {rec['variables']} {rec['clauses']}\n".encode(), "Wrong header")
            if common is None:
                common = b"".join(islice(file, COMMON))
                check(common.count(b"\n") == COMMON, "Missing shared clauses")
                used = {abs(int(v)) for line in common.splitlines() for v in line.split()[:-1]}
                check(used == set(range(1,CUTOFF+1)), "Unexpected common variable set")
            else:
                check(file.read(len(common)) == common, "Shared DIMACS prefix differs")
            tail = file.read()
        signed = [list(map(int,line.split())) for line in tail.splitlines()]
        check(len(signed)+COMMON == rec["clauses"] and all(c and c[-1]==0 and
              all(0<abs(l)<=rec["variables"] for l in c[:-1]) for c in signed), "Invalid raw tail")
        prefix_hash = sha256(common).hexdigest()
        first_suffixes.append(signed[0])
        model = json.loads(gzip.decompress(decoder.read_bytes()))
        blocks, atoms = model["blocks"], model["atoms"]
        common_blocks = len(blocks)-2
        block_sha = compact_hash(blocks[:common_blocks])
        atom_sha = compact_hash(atoms[:CUTOFF+1])
        if reports:
            check((atom_sha,block_sha)==(reports[0]["shared_atom_sha"],reports[0]["shared_block_sha"]),
                  "A shared variable or block changed semantic meaning")
        check(common_blocks==5855 and blocks[-3]["first_clause"]==COMMON and
              blocks[-3]["role"]==["root_degree_ten"] and blocks[-3]["literal"]==83433,
              "Wrong final common block")
        check(blocks[-2]["inputs"]==list(range(83434,83458)) and blocks[-1]["inputs"]==
              list(range(-83434,-83458,-1)) and [b["cap"] for b in blocks[-2:]]==[hi-1,25-lo],
              "Wrong degree flags or interval bounds in last two blocks")
        keys=[]
        for kind, block, pos, threshold in atoms[CUTOFF+1:]:
            check(kind=="count" and block in (common_blocks,common_blocks+1), "Unexpected fresh atom")
            keys.append(f".{'upper' if block==common_blocks else 'lower'} {pos} {threshold}")
        body = [row[:-1] for row in signed]
        if by_position:
            names.append(numbered_leaf(out,i,keys,body,(lo,hi)))
        else:
            names.append(lean_leaf(out,i,keys,body))
        reports.append({"range":[lo,hi], "new_variables":len(keys), "suffix_clauses":len(signed),
                        "counter_rows":24*sum(b["cap"] < 24 for b in blocks[-2:]),
                        "suffix_sha256":sha256(tail).hexdigest(), "cnf_sha256":rec["cnf_sha256"],
                        "shared_atom_sha":atom_sha, "shared_block_sha":block_sha})
        del model, atoms, blocks
    check(len({tuple(row) for row in first_suffixes})>1, "The common prefix extends further")
    report={"early_boundaries":root_counts, "common_clauses":COMMON, "common_variables":CUTOFF,
            "common_bytes":len(common), "shared_blocks":5855, "raw_prefix_sha256":prefix_hash,
            "leaves":reports,"suffix_clause_occurrences":sum(r["suffix_clauses"] for r in reports),
            "suffix_variables":sum(r["new_variables"] for r in reports)}
    (out/"factor.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    final = numbered_archive(out,names) if by_position else aggregate(out,names)
    return names, final, report


def run():
    limits = restrict(memory_mib=1200, minimum_mib=640, concurrent_jobs=2)
    out=RAMSEY_FILES/"degree-ten-position-rows"/os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True)
    print("local caps",json.dumps(limits),flush=True)
    print("1024 five-vertex colourings and K11,11",baseline(),flush=True)
    names, final, report = prepare(RAMSEY_FILES,out,by_position=True)
    print("Independent prefix count",json.dumps(report["early_boundaries"]),flush=True)
    print("Common/suffix clauses",COMMON,report["suffix_clause_occurrences"],"prefix SHA-256",
          report["raw_prefix_sha256"],flush=True)
    print('::orx:: {"phase":"factor","step":6,"of":6,"m":{"factored_formulas":6}}',flush=True)
    elan=Path(os.environ.get("ELAN_HOME",Path.home()/".elan"))
    lean=elan/"toolchains"/f"leanprover--lean4---v{VERSION}"/"bin"/("lean.exe" if os.name=="nt" else "lean")
    env=dict(os.environ,LEAN_PATH=str(out),LEAN_NUM_THREADS="1")
    env["PATH"]=str(lean.parent)+os.pathsep+env.get("PATH","")
    rc,version,_,_=execute([lean,"--version"],env)
    check(rc==0 and f"version {VERSION}," in version,"Wrong platform toolchain")
    cores = ["DegreeTenSharedPrefix","DegreeTenCounterRows"]
    for name in [*DEPS,*cores]:
        shutil.copyfile(Path(__file__).with_name("lean")/(name+".lean"),out/(name+".lean"))
    records, completed, replay, failures = [], [], [], {}
    expected={cores[0]:{"common_unsat_of_six"}, cores[1]:{"checked_suffix"}, final:{"archived_common_unsat"}}
    expected.update(dict.fromkeys(names,{"decoded","rejects_flipped_sign","rejects_swapped_rows"}))

    def compile_module(name):
        src,olean=out/(name+".lean"),out/(name+".olean")
        rc,log,seconds,free=execute([lean,"-j1","-s","32768","-R",out,"-o",olean,src],env,timeout=120)
        (out/(name+".log")).write_text(log+"\n",encoding="utf8")
        check(rc==0 and olean.exists() and "sorryAx" not in log and "declaration uses 'sorry'" not in log,
              f"Failed to elaborate {name}: {log}")
        records.append({"module":name,"source_sha256":sha(src),"olean_sha256":sha(olean),
                        "axioms":read_axioms(log,expected[name]) if name in expected else {},
                        "seconds":seconds,"minimum_available_mib":free})

    checker=lean.with_name("leanchecker"+lean.suffix)

    def replay_module(name):
        rc,log,_,_=execute([checker,"--verbose",name],env,timeout=120)
        (out/(name+"-kernel.log")).write_text(log+"\n",encoding="utf8")
        check(rc==0 and f"replaying {name}" in log.splitlines(), "Kernel replay failed for "+name)
        replay.append(name)

    def checkpoint():
        newest = out / "progress.tmp"
        newest.write_text(json.dumps({"compiled":records,"replayed":replay,
            "proved_intervals":[INTERVALS[i] for i in completed],"failures":failures},indent=2)+"\n",
            encoding="utf8")
        newest.replace(out/"progress.json")

    for name in [*DEPS,*cores]:
        compile_module(name)
    for name in cores:
        replay_module(name)
    checkpoint()
    print('::orx:: {"phase":"suffix","step":0,"of":6,"m":{"kernel_suffixes":0}}',flush=True)
    for i in (1, 3, 2, 4, 0, 5):
        name = names[i]
        support = [p.stem for p in sorted(out.glob(name+"Part*.lean"))]
        try:
            for module in [*support,name]:
                compile_module(module)
                replay_module(module)
                checkpoint()
        except ValueError as error:
            failures[name] = str(error)
            checkpoint()
            print(f"Interval {INTERVALS[i]} did not elaborate: {error}",flush=True)
            continue
        completed.append(i)
        checkpoint()
        print("Concrete interval suffix",INTERVALS[i],report["leaves"][i]["counter_rows"],"rows",
              report["leaves"][i]["suffix_clauses"],"clauses, 2 rejected corruptions",flush=True)
        rows = sum(report["leaves"][j]["counter_rows"] for j in completed)
        clauses = sum(report["leaves"][j]["suffix_clauses"] for j in completed)
        print("::orx:: "+json.dumps({"phase":"suffix","step":len(completed),"of":6,
                                     "m":{"kernel_suffixes":len(completed),"checked_rows":rows,
                                          "checked_clauses":clauses,"rejected_controls":2*len(completed)}}),flush=True)
    if not failures:
        compile_module(final)
        replay_module(final)
        checkpoint()
    print("::orx:: "+json.dumps({"phase":"replay","step":len(replay),"of":len(replay),
                                  "m":{"replayed_modules":len(replay)}}),flush=True)
    receipt={"toolchain":version,"limits":limits,"factor_sha256":sha(out/"factor.json"),
             "modules":records,"replayed":replay,"proved_intervals":[INTERVALS[i] for i in completed],
             "failures":failures,"open":["Graph-to-common-model implication",
                                        "Bind the archived common prefix and its variable bound in Lean",
                                        "Kernel proofs of the six full CNF refutations"]}
    result=out/"manifest.json"
    result.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
    check(not failures, f"Completed {len(completed)} of six intervals; see {result}")
    print("Six archived range tails checked in Lean. Manifest SHA-256",sha(result),flush=True)
