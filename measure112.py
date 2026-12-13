"""Report LF bytes for the 112 proof using the exact theorem's import graph."""
from verify_closure import closure, source


def main():
    deps, _, _ = closure(["LeapsInBounds.Proofs.Book310.RamseyExact"])
    root = "LeapsInBounds.Proofs.OneLow112.Finish112"
    other = set()
    stack = ["LeapsInBounds.Proofs.Book310.RamseyExact"]
    while stack:
        m = stack.pop()
        if m != root and m not in other:
            other.add(m)
            stack.extend(deps[m])
    branch = set(closure([root])[0])
    exclusive = set(deps) - other
    assert root in exclusive and exclusive <= branch
    intervals = {m for m in exclusive if ".OneLow112.Hard" in m}
    chunks = {m for m in exclusive if ".OneLow112.CertChunk" in m}
    assert len(intervals) == 106 and len(chunks) == 64
    for label, names in [("intervals", intervals), ("certificate chunks", chunks),
                         ("112 only", exclusive), ("112 including shared", branch),
                         ("exact", set(deps))]:
        total = sum(len(source(m).read_bytes().replace(b"\r\n", b"\n")) for m in names)
        print(f"{label:22} {len(names):4} modules {total:10} bytes")


if __name__ == "__main__":
    main()
