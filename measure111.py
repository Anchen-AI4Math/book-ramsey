"""Report LF source sizes for the triangle case of 111 and the exact theorem."""
from verify_closure import closure, source


def main():
    graph, _, _ = closure(["LeapsInBounds.Proofs.Book310.RamseyExact"])
    base = "LeapsInBounds.Proofs.BookRamseyDefectTr"
    root = base + "iangleClose"
    other = set()
    stack = ["LeapsInBounds.Proofs.Book310.RamseyExact"]
    while stack:
        m = stack.pop()
        if m != root and m not in other:
            other.add(m)
            stack.extend(graph[m])
    branch = set(closure([root])[0])
    only = set(graph) - other
    batches = {n for n in graph if n.startswith(base + "Batch")}
    cohort = {n for n in batches if "x" in n}
    readers = {base + s for s in ("Digits", "Replay", "Trees")}
    orbit = {n for n in graph if n.startswith(base + "K")} | {base + "OrbitReplay"}
    assert len(orbit) == 15 and orbit <= only
    assert len(batches) == 144 and len(cohort) == 57 and batches | readers <= only <= branch
    for label, names in [("Cohort", cohort), ("Duel", batches - cohort),
                         ("batches and readers", batches | readers),
                         ("orbit and reader", orbit), ("total replaced", orbit | batches | readers),
                         ("triangle only", only), ("triangle with shared", branch),
                         ("exact", set(graph))]:
        total = sum(len(source(m).read_bytes().replace(b"\r\n", b"\n")) for m in names)
        print(f"{label:22} {len(names):4} modules {total:10} bytes")


if __name__ == "__main__":
    main()
