"""Measure the source contribution of the 109 branch in LF bytes."""
from verify_closure import closure, source


def main():
    deps, _, _ = closure(["LeapsInBounds.Proofs.Book310.RamseyExact"])
    root = "LeapsInBounds.Proofs.SevenLowFinish"
    other = set()
    stack = ["LeapsInBounds.Proofs.Book310.RamseyExact"]
    while stack:
        m = stack.pop()
        if m != root and m not in other:
            other.add(m)
            stack.extend(deps[m])
    branch = set(closure([root])[0])
    exclusive = set(deps) - other
    assert exclusive <= branch
    bits = {m for m in branch if ".SevenLow.Case" in m and m.endswith("Bits")}
    assert len(bits) == 19
    for label, names in [("trace modules", bits), ("109 only", exclusive),
                         ("109 including shared", branch), ("exact", set(deps))]:
        total = sum(len(source(m).read_bytes().replace(b"\r\n", b"\n")) for m in names)
        print(f"{label:22} {len(names):4} modules {total:10} bytes")


if __name__ == "__main__":
    main()
