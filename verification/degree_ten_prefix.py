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
    src = ["import DegreeTenSharedPrefix", "open Std.Sat",
           "open LeapsInBounds.BookRamsey.DegreeTenRange", "namespace " + name,
           "set_option maxRecDepth 8192", "set_option maxHeartbeats 8000000",
           "def keys : Array Key := #[" + ",\n".join(keys) + "]"]
    pieces = []
    for offset in range(0, len(suffix), 32):
        label = f"rows{offset//32}"
        clauses = []
        for row in suffix[offset:offset+32]:
            clauses.append("[" + ",".join(f"({abs(v)-1},{str(v>0).lower()})" for v in row) + "]")
        src.append(f"def {label} : List (CNF.Clause Nat) := [\n" + ",\n".join(clauses) + "]")
        pieces.append(label)
    src.append("def clauses : List (CNF.Clause Nat) := " + " ++ ".join(pieces))
    src.append(f"theorem decoded : mapped keys clauses = template ({i} : Fin 6) := by decide +kernel")
    src.extend(["#print axioms decoded", "end " + name, ""])
    (out/(name+".lean")).write_text("\n".join(src), encoding="utf8")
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
    src.extend("  · subst i; exact " + leaf + ".decoded" for leaf in names)
    src += ["theorem archived_common_unsat (common : CNF Nat)",
            "    (old : ∀ v, common.VarMem v → v < cutoff)",
            "    (refuted : ∀ i, (common ++ (⟨(clauses i).toArray⟩ : CNF Nat)).Unsat) : common.Unsat :=",
            "  common_unsat_of_six common keys clauses old decoded refuted",
            "#print axioms archived_common_unsat", "end " + name, ""]
    (out/(name+".lean")).write_text("\n".join(src), encoding="utf8")
    return name


def compact_hash(data):
    return sha256(json.dumps(data,separators=(",",":")).encode("ascii")).hexdigest()


def prepare(data, out):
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
        names.append(lean_leaf(out,i,keys,[row[:-1] for row in signed]))
        reports.append({"range":[lo,hi], "new_variables":len(keys), "suffix_clauses":len(signed),
                        "suffix_sha256":sha256(tail).hexdigest(), "cnf_sha256":rec["cnf_sha256"],
                        "shared_atom_sha":atom_sha, "shared_block_sha":block_sha})
        del model, atoms, blocks
    check(len({tuple(row) for row in first_suffixes})>1, "The common prefix extends further")
    report={"early_boundaries":root_counts, "common_clauses":COMMON, "common_variables":CUTOFF,
            "common_bytes":len(common), "shared_blocks":5855, "raw_prefix_sha256":prefix_hash,
            "leaves":reports,"suffix_clause_occurrences":sum(r["suffix_clauses"] for r in reports),
            "suffix_variables":sum(r["new_variables"] for r in reports)}
    (out/"factor.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    return names, aggregate(out,names), report


def run():
    limits = restrict(memory_mib=1200, minimum_mib=820, concurrent_jobs=1)
    out=RAMSEY_FILES/"degree-ten-kernel-suffixes"/os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True)
    print("local caps",json.dumps(limits),flush=True)
    print("1024 five-vertex colourings and K11,11",baseline(),flush=True)
    names, final, report = prepare(RAMSEY_FILES,out)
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
    core="DegreeTenSharedPrefix"
    for name in [*DEPS,core]:
        shutil.copyfile(Path(__file__).with_name("lean")/(name+".lean"),out/(name+".lean"))
    records=[]
    expected={core:"common_unsat_of_six", final:"archived_common_unsat", **dict.fromkeys(names,"decoded")}
    for name in [*DEPS,core,*names,final]:
        src,olean=out/(name+".lean"),out/(name+".olean")
        rc,log,seconds,free=execute([lean,"-j1","-s","32768","-R",out,"-o",olean,src],env,timeout=120)
        (out/(name+".log")).write_text(log+"\n",encoding="utf8")
        check(rc==0 and olean.exists() and "sorryAx" not in log and "declaration uses 'sorry'" not in log,
              f"Failed to elaborate {name}: {log}")
        records.append({"module":name,"source_sha256":sha(src),"olean_sha256":sha(olean),
                        "axioms":read_axioms(log,{expected[name]}) if name in expected else {},
                        "seconds":seconds,"minimum_available_mib":free})
        if name in names:
            i=names.index(name)+1
            print("Concrete interval suffix",i,report["leaves"][i-1]["suffix_clauses"],flush=True)
            print("::orx:: "+json.dumps({"phase":"suffix","step":i,"of":6,
                                         "m":{"kernel_suffixes":i}}),flush=True)
    checker=lean.with_name("leanchecker"+lean.suffix)
    for name in [core,*names,final]:
        rc,log,_,_=execute([checker,"--verbose",name],env,timeout=120)
        (out/(name+"-kernel.log")).write_text(log+"\n",encoding="utf8")
        check(rc==0 and f"replaying {name}" in log, "Kernel replay failed for "+name)
    print('::orx:: {"phase":"replay","step":8,"of":8,"m":{"replayed_modules":8}}',flush=True)
    receipt={"toolchain":version,"limits":limits,"factor_sha256":sha(out/"factor.json"),
             "modules":records,"open":["Graph-to-common-model implication",
                                        "Bind the archived common prefix and its variable bound in Lean",
                                        "Kernel proofs of the six full CNF refutations"]}
    result=out/"manifest.json"
    result.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
    print("Six archived range tails checked in Lean. Manifest SHA-256",sha(result),flush=True)
