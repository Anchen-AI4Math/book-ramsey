"""Stream-check the semantic decoder for the six archived degree-ten CNFs."""

from collections import Counter
from contextlib import contextmanager
import gzip
import hashlib
from itertools import combinations, product
import json
import os
from pathlib import Path

from baseline import baseline
from exact.local_driver import check_pressure, restrict


FIRST = "dee75dc1-d830-4436-bdb9-229fa8ea4423"
LAST = "59f5abab-1292-4203-bcf5-0346389799bf"
N = 25
LEAVES = ((1,4),(5,9),(10,12),(13,15),(16,20),(21,25))
EDGES = tuple(combinations(range(N), 2))
IDS = {edge: i for i, edge in enumerate(EDGES, 1)}
RING = {tuple(sorted((3+i,3+(i+1)%8))) for i in range(8)}


def edge_id(u, v):
    return IDS[min(u,v), max(u,v)]


def read(path):
    return json.loads(path.read_bytes())


def progress(phase, step, total, **values):
    print("::orx:: " + json.dumps({"phase":phase, "step":step, "of":total, "m":values}), flush=True)


class Tape:
    """Maintain one-based identifiers and match each canonical DIMACS line."""

    def __init__(self, stream):
        self.stream = stream
        self.digest = hashlib.sha256()
        self.atoms = [None]
        self.blocks = []
        self.clauses = 0
        self.header = self.line()

    def line(self):
        line = self.stream.readline()
        self.digest.update(line)
        return line

    def allocate(self, label, *args):
        self.atoms.append([label, *args])
        return len(self.atoms)-1

    @contextmanager
    def block(self, kind, **params):
        index = len(self.blocks)
        params.update(kind=kind, first_clause=self.clauses+1)
        self.blocks.append(params)
        yield index
        params["clause_count"] = self.clauses+1-params["first_clause"]

    def emit(self, *row):
        if any(abs(lit) >= len(self.atoms) or lit == 0 for lit in row):
            raise ValueError("Clause references an unallocated variable")
        expected = (" ".join(map(str, (*row, 0))) + "\n").encode("ascii")
        self.clauses += 1
        actual = self.line()
        if actual != expected:
            raise ValueError(f"Clause {self.clauses} differs: expected {expected!r}, received {actual!r}")

    def finish(self, expected_sha):
        variables = len(self.atoms)-1
        assert self.line() == b""
        assert self.header == f"p cnf {variables} {self.clauses}\n".encode("ascii")
        assert self.digest.hexdigest() == expected_sha
        assert sum(block["clause_count"] for block in self.blocks) == self.clauses
        return {
            "cnf_sha256":expected_sha, "variables":variables, "clauses":self.clauses,
            "root_prefix_clauses":self.root_prefix_clauses, "root_prefix_variables":self.root_prefix_variables,
            "atom_kinds":dict(Counter(row[0] for row in self.atoms[1:])),
            "block_kinds":dict(Counter(row["kind"] for row in self.blocks)),
        }


def counter(tape, inputs, cap, role, gate=None):
    with tape.block("counter", inputs=list(inputs), cap=cap, gate=gate, role=role) as block:
        if cap >= len(inputs):
            return
        suffix = () if gate is None else (-gate,)
        if cap == 0:
            for lit in inputs:
                tape.emit(-lit, *suffix)
            return
        previous = {}
        for pos, lit in enumerate(inputs, 1):
            if cap in previous:
                tape.emit(-lit, -previous[cap], *suffix)
            if pos == len(inputs):
                break
            current = {j:tape.allocate("count", block, pos, j) for j in range(1, min(pos,cap)+1)}
            for j, mark in current.items():
                if j in previous:
                    tape.emit(-previous[j], mark, *suffix)
                if j >= 2:
                    tape.emit(-lit, -previous[j-1], mark, *suffix)
                else:
                    tape.emit(-lit, mark, *suffix)
            previous = current


def lex(tape, pairs, action):
    with tape.block("lex", pairs=pairs, action=action) as block:
        guard = ()
        for i, (x,y) in enumerate(pairs):
            tape.emit(*guard, x, -y)
            if i+1 < len(pairs):
                flag = tape.allocate("equal_prefix", block, i)
                tape.emit(*guard, -x, -y, flag)
                tape.emit(*guard, x, y, flag)
                guard = (-flag,)


def at_least_two(tape, prefix, inputs):
    for k in range(len(inputs)):
        tape.emit(*prefix, *inputs[:k], *inputs[k+1:])


def decode(tape, interval):
    for u,v in EDGES:
        assert tape.allocate("edge",u,v) == IDS[u,v]
    pages = {pair:([],[]) for pair in EDGES}
    for u,v,w in combinations(range(N),3):
        edges = ((u,v),(u,w),(v,w))
        for index, color in enumerate((True,False)):
            sides = [IDS[e] if color else -IDS[e] for e in edges]
            mark = tape.allocate("triangle",color,u,v,w)
            with tape.block("triangle", sides=sides, output=mark):
                tape.emit(*(-s for s in sides), mark)
                for e, side in zip(edges,sides,strict=True):
                    tape.emit(-mark, side)
                    pages[e][index].append(mark)
    for e, (red,blue) in pages.items():
        counter(tape,red,2,["red_pages",*e])
        counter(tape,blue,9,["blue_pages",*e])

    fixed = {pair:pair in RING for pair in combinations(range(1,11),2)}
    fixed.update({(0,v):v<=10 for v in range(1,N)})
    for pair, red in fixed.items():
        mark = IDS[pair] if red else -IDS[pair]
        with tape.block("unit", literal=mark, role=["fixed_root_neighbourhood",*pair]):
            tape.emit(mark)
    for v in range(1,N):
        incident = [edge_id(v,w) for w in range(N) if v!=w]
        counter(tape,incident,10,["max_red_degree",v])
        counter(tape,[-x for x in incident],17,["min_red_degree",v])
        if v>10:
            counter(tape,[-edge_id(v,w) for w in range(11,N) if v!=w],9,["root_blue_pages",v])
    for u,v in combinations(range(11,N),2):
        pairs = [(edge_id(u,w),edge_id(v,w)) for w in range(1,N) if w not in (u,v)]
        lex(tape,pairs,["outside_swap",u,v])
    tape.root_prefix_clauses = tape.clauses
    tape.root_prefix_variables = len(tape.atoms)-1
    check_pressure()

    for swap, shift, step in product((False,True),range(8),(-1,1)):
        permutation = list(range(N))
        if swap:
            permutation[1:3] = [2,1]
        for j in range(8):
            permutation[3+j] = 3+(shift+step*j)%8
        assert all(fixed[tuple(sorted((permutation[u],permutation[v])))] == color
                   for (u,v), color in fixed.items())
        pairs = [(IDS[u,v],edge_id(permutation[u],permutation[v]))
                 for u,v in EDGES if u>0 and v>10]
        lex(tape,[(x,y) for x,y in pairs if x!=y],["root_stabilizer",swap,shift,step])

    high = [tape.allocate("degree_ten",v) for v in range(N)]
    zeros = [[] for _ in range(N)]
    for (u,v), edge in IDS.items():
        mark = tape.allocate("zero_red_pages",u,v)
        red_pages, _ = pages[u,v]
        assert len(red_pages) == len(set(red_pages)) == 23
        with tape.block("spine", edge=edge, zero=mark, pages=red_pages, endpoints=[high[u],high[v]]):
            tape.emit(-mark,edge)
            tape.emit(-edge,mark,*red_pages)
            for page in red_pages:
                tape.emit(-mark,-page)
            for vtx in (u,v):
                at_least_two(tape,(-high[vtx],-edge,mark),red_pages)
                zeros[vtx].append(mark)
    for v, flag in enumerate(high):
        incident = [edge_id(v,w) for w in range(N) if v!=w]
        counter(tape,incident,9,["below_ten",v],gate=-flag)
        counter(tape,[-x for x in incident],14,["equal_ten",v],gate=flag)
        counter(tape,zeros[v],2,["zero_page_upper",v],gate=flag)
        with tape.block("at_least_two", prefix=[-flag], inputs=zeros[v], role=["zero_page_lower",v]):
            at_least_two(tape,(-flag,),zeros[v])
    with tape.block("unit", literal=high[0], role=["root_degree_ten"]):
        tape.emit(high[0])
    lo, hi = interval
    counter(tape,high[1:],hi-1,["range_upper",lo,hi])
    counter(tape,[-x for x in high[1:]],25-lo,["range_lower",lo,hi])


def write_decoder(path, tape, bounds):
    payload = {
        "format":"book-ramsey-degree-ten-decoder-v1", "order":N, "count_interval":list(bounds),
        "numbering":"one-based CNF variables and clauses; zero-based block references",
        "atoms":tape.atoms, "blocks":tape.blocks,
    }
    with path.open("xb") as raw:
        with gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as packed:
            packed.write(json.dumps(payload, separators=(",",":")).encode("utf-8"))


def run():
    limits = restrict(memory_mib=224, minimum_mib=128)
    print("local caps",json.dumps(limits),flush=True)
    root = Path.home() / ".local/share/openresearch/files/book-ramsey/theory-certificates"
    group = root / "all-ten-pages"
    out = root / "degree-ten-semantic-decoder" / os.environ["ORX_RUN_ID"]
    out.mkdir(parents=True,exist_ok=False)
    coverage = group / LAST / "combined-coverage.json"
    leaves = {tuple(row["range"]):row for row in read(coverage)["leaves"]}
    assert tuple(sorted(leaves)) == LEAVES and {row["run"] for row in leaves.values()} == {FIRST,LAST}
    progress("verify",0,1)
    print("1024 five-vertex colourings and K11,11",baseline(),flush=True)
    progress("verify",1,1)
    progress("decode",0,6)
    reports = []
    for index,bounds in enumerate(LEAVES,1):
        check_pressure()
        lo, hi = bounds
        row = leaves[bounds]
        cnf = group / row["run"] / f"count-{lo:02d}-{hi:02d}" / "formula.cnf"
        with cnf.open("rb") as stream:
            tape = Tape(stream)
            decode(tape,bounds)
            result = tape.finish(row["cnf_sha256"])
        assert result["clauses"] == row["lrat"]["cnf_clauses"]
        destination = out / f"count-{lo:02d}-{hi:02d}.decoder.json.gz"
        write_decoder(destination,tape,bounds)
        with destination.open("rb") as stream:
            compressed_sha = hashlib.file_digest(stream,"sha256").hexdigest()
        report = {"range":list(bounds), "source_run":row["run"], "decoder_file":destination.name,
                  "decoder_sha256":compressed_sha, **result}
        reports.append(report)
        print(json.dumps(report),flush=True)
        progress("decode",index,6,matched_cnfs=index,decoded_clauses=sum(r["clauses"] for r in reports))
    result = {"resources":limits, "source_coverage_sha256":hashlib.sha256(coverage.read_bytes()).hexdigest(),
              "scope":"Full ordered decoder checked by streaming Python replay. Lean verification of imported decoders is separate.",
              "cases":reports}
    (out/"report.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")