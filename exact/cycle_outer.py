"""Build the 112-edge incidence catalogue, refute its row completions, and replay the certificates."""

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from . import cycle_census
from .cycle_tree import case_rows, check_tree, export_lrat
from .cyclic import triangle_score, write_json
from .local_driver import RESERVE, free_bytes, restrict


CATALOGUE_HASH="f60abbe6ffdc4c2db369744ba21a40e13ed782b41dcaa2376957eb26648e5a2f"


def catalogue(directory):
    digest=hashlib.sha256()
    bins={}
    for e in range(17):
        data=(directory/f"designs-{e:02d}.bin").read_bytes()
        if len(data)%17:
            raise ValueError("Partial catalogue record")
        digest.update(bytes([e])+len(data).to_bytes(8,"little")+data)
        bins[e]=[tuple(data[i:i+17]) for i in range(0,len(data),17)]
    if digest.hexdigest()!=CATALOGUE_HASH:
        raise ValueError("Catalogue differs from the fully checked 16113 representatives")
    return bins


def verify_witness(out, bins):
    from verifier import evaluate
    e,index,*rows=map(int,(out/"witness-rows.txt").read_text().split())
    groups=bins[e][index][1:]
    if len(rows)!=16 or any(r.bit_count()!=6 or r>>t&1 for t,r in enumerate(rows)):
        raise ValueError("Incorrect exterior row degrees")
    red={(0,1+s) for s in range(8)}
    red.update(tuple(sorted((1+s,1+(s+1)%8))) for s in range(8))
    red.update((1+s,9+t) for t,g in enumerate(groups) for s in range(8) if g>>s&1)
    for i in range(16):
        for j in range(i+1,16):
            if (rows[i]>>j&1)!=(rows[j]>>i&1):
                raise ValueError("Asymmetric exterior model")
            if rows[i]>>j&1:
                red.add((9+i,9+j))
    graph={"n":25,"red_edges":sorted(red)}
    metrics=evaluate(graph,3,10)
    if len(red)!=112 or metrics["violated_spines"] or triangle_score(graph,3,10)!=(0,0):
        raise ValueError("The reconstructed witness fails triangle or spine verification")
    write_json(out/"witness.json",graph)
    return metrics


def audit(out, budget=None, create_example=False, interrupted=False):
    bins=catalogue(out/"catalogue")
    stats=Counter()
    seen=set()
    by_e={e:Counter() for e in bins}
    max_nodes=0
    total_nodes=0
    replay_nodes=0
    end=time.monotonic()+budget if budget is not None else float("inf")
    replay_enabled=True
    example=None
    with (out/"trees.bin").open("rb") as traces:
        for e,index,weight,status,nodes,offset in case_rows(out):
            if (e,index) in seen or e not in bins or not 0<=index<len(bins[e]):
                raise ValueError("Unexpected or repeated case")
            seen.add((e,index))
            design=bins[e][index]
            if weight!=design[0] or nodes<1 or traces.tell()!=offset:
                raise ValueError("Incorrect case weight, node count or certificate offset")
            state={-1:"unknown",0:"excluded",1:"witness"}[status]
            stats[state]+=1
            by_e[e][state]+=1
            if state=="excluded":
                payload=traces.read(nodes)
                if len(payload)!=nodes:
                    raise ValueError("Missing certificate bytes")
                max_nodes=max(max_nodes,nodes)
                total_nodes+=nodes
                if replay_enabled:
                    if len(seen)%64==1 and (time.monotonic()>=end or free_bytes()<RESERVE):
                        replay_enabled=False
                    else:
                        checked=check_tree(design[1:],payload)
                        if checked!=nodes:
                            raise ValueError("Incorrect replay length")
                        replay_nodes+=checked
                        stats["replayed"]+=1
                        by_e[e]["replayed"]+=1
                        if create_example and example is None and 1<nodes<=100:
                            example=(e,index,design[1:],payload)
        if traces.read(1) and not interrupted:
            raise ValueError("Unindexed refutation bytes")
    size=sum(len(v) for v in bins.values())
    unanswered=size-stats["excluded"]-stats["witness"]
    result={"catalogue":size,"processed":len(seen),"native_excluded":stats["excluded"],
            "witnesses":stats["witness"],"unprocessed":size-len(seen),"unresolved":unanswered,
            "replayed":stats["replayed"],"tree_nodes":total_nodes,"replayed_nodes":replay_nodes,
            "max_tree_nodes":max_nodes,"all_excluded":stats["excluded"]==size,
            "all_replayed":stats["replayed"]==size,"by_multiplicity":by_e,
            "tree_sha256":cycle_census.checksum(out/"trees.bin"),
            "cases_sha256":cycle_census.checksum(out/"cases.tsv")}
    if stats["witness"]:
        result["witness_metrics"]=verify_witness(out,bins)
    if example:
        e,i,groups,payload=example
        result["lrat_example"]={"e":e,"index":i,**export_lrat(groups,payload,out/"lrat-example")}
    return result


def explore(out):
    out.mkdir(parents=True,exist_ok=False)
    root=out/"catalogue"
    print('::orx:: {"phase":"catalogue","step":0,"of":1}',flush=True)
    cycle_census.explore(root)
    bins=catalogue(root)
    size=sum(len(v) for v in bins.values())
    del bins
    print("Checked catalogue hash",CATALOGUE_HASH,"cases",size,flush=True)
    print('::orx:: {"phase":"catalogue","step":1,"of":1}',flush=True)
    compiler=shutil.which("gcc") or shutil.which("clang")
    src=Path(__file__).with_suffix(".c").resolve()
    with tempfile.TemporaryDirectory() as tmp:
        binary=Path(tmp)/("outer-rows.exe" if os.name=="nt" else "outer-rows")
        command=[compiler,"-std=c99","-O2","-Wall","-Wextra",str(src),"-o",str(binary)]
        code,reason,minimum=cycle_census.limited_call(command,out/"compiler.log",30)
        if code!=0:
            raise RuntimeError(f"Compilation failed ({reason}): {(out/'compiler.log').read_text(errors='replace')}")
        write_json(out/"build.json",{"compiler":subprocess.check_output([compiler,"--version"],text=True).splitlines()[0],
                   "flags":command[1:5],"source_sha256":cycle_census.checksum(src),
                   "executable_sha256":cycle_census.checksum(binary),"node_limit":16000,"seconds_limit":180})
        print('::orx:: {"phase":"outer","step":0,"of":16113}',flush=True)
        code,reason,minimum=cycle_census.limited_call([str(binary),str(root),str(out)],out/"native.log",180)
    if code!=0 and reason is None:
        raise RuntimeError((out/"native.log").read_text(errors="replace")[-1500:])
    cases=list(case_rows(out))
    print("::orx:: "+json.dumps({"phase":"outer","step":len(cases),"of":size}),flush=True)
    print('::orx:: {"phase":"replay","step":0,"of":16113}',flush=True)
    result=audit(out,budget=140,create_example=True,interrupted=reason is not None)
    result.update(native_stop=reason,minimum_native_free_mib=minimum)
    write_json(out/"summary.json",result)
    print("112-edge exterior search",json.dumps({k:v for k,v in result.items() if k!="by_multiplicity"}),flush=True)
    print("::orx:: "+json.dumps({"phase":"replay","step":result["replayed"],"of":size,"m":{
        k:result[k] for k in ("catalogue","native_excluded","replayed","witnesses","unresolved",
                              "tree_nodes","max_tree_nodes")}}),flush=True)


def run():
    out=Path.home()/".local/share/openresearch/files/book-ramsey/eight-cycle-outer"/os.environ["ORX_RUN_ID"]
    explore(out)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    action=parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--out",type=Path)
    action.add_argument("--audit",type=Path)
    args=parser.parse_args()
    print(restrict(memory_mib=160,minimum_mib=80),flush=True)
    if args.audit:
        print(json.dumps(audit(args.audit)))
    else:
        explore(args.out.resolve())
