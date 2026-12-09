"""Rebuild the 110-edge CNFs from a low graph and its outside attachments."""

from itertools import combinations

from exact.general import at_most, lex_ge
from exact.page_cnf import Formula


def remaining_deficits(low, masks):
    """Total unused codegree at each low vertex after its four low partners."""
    result = []
    for u, row in enumerate(low):
        residual = 2 * row.bit_count() - 4
        for v in range(len(low)):
            if u == v:
                continue
            pair = (1 << u) | (1 << v)
            common = (row & low[v]).bit_count() + sum(m & pair == pair for m in masks)
            if common > 2:
                raise ValueError("Too many common red neighbours at a low pair")
            residual -= 2 - common
        if residual < 0:
            raise ValueError("Low-pair deficits exceed the row budget")
        result.append(residual)
    return result


def upper(formula, inputs, limit, when=None):
    if limit >= len(inputs):
        return
    if limit < 0:
        formula.clause(*([] if when is None else [-when]))
        return
    start = len(formula.clauses)
    at_most(formula, inputs, limit)
    if when is not None:
        for index in range(start, len(formula.clauses)):
            formula.clauses[index] += (-when,)


def between(formula, inputs, lo, hi):
    upper(formula, inputs, hi)
    upper(formula, [-x for x in inputs], len(inputs) - lo)


def thresholds(formula, inputs, width):
    # q(i,j) may be set to the truth of "at least j of the first i".
    before = {}
    for length, literal in enumerate(inputs, 1):
        after = {}
        for count in range(1, min(length, width) + 1):
            q = after[count] = formula.variable()
            carry = [before[count]] if count in before else []
            formula.clause(-q, *carry, literal)
            if count > 1:
                formula.clause(-q, *carry, before[count - 1])
        before = after
    return before


def gadget_controls():
    """Exhaustively quantify the auxiliary bits of the two counter encodings."""
    def extends(formula, primary, mask):
        for suffix in range(1 << (formula.variables-primary)):
            word = mask | (suffix << primary)
            if all(any(bool(word & (1 << (abs(lit)-1))) == (lit > 0) for lit in clause)
                   for clause in formula.clauses):
                return True
        return False

    tests = 0
    for limit in range(-1,4):
        for gate in (None,4,-4):
            f = Formula(4)
            upper(f,[1,-2,3],limit,gate)
            for mask in range(16):
                active = gate is None or bool(mask & 8) == (gate > 0)
                count = ((mask ^ 2) & 7).bit_count()
                assert extends(f,4,mask) == (not active or count <= limit)
                tests += 1
    for cutoff in (1,2,3):
        f = Formula(3)
        flags = thresholds(f,[1,-2,3],3)
        f.clause(flags[cutoff])
        for mask in range(8):
            assert extends(f,3,mask) == ((mask ^ 2).bit_count() >= cutoff)
            tests += 1
    return tests


def rebuild(low, masks, split):
    if len(low) != 5 or len(masks) != 20:
        raise ValueError("The 110-edge split needs five low vertices and twenty high ones")
    residual = remaining_deficits(low, masks)
    vertices = range(len(masks))
    pairs = list(combinations(vertices, 2))
    ids = {pair: i for i, pair in enumerate(pairs, 1)}
    f = Formula(len(pairs))

    def edge(x, y):
        return ids[tuple(sorted((x, y)))]

    empty = {z: [] for z in vertices if masks[z] == 0}
    if split is not None:
        if len(empty) != 3 or split not in range(4):
            raise ValueError("Invalid empty-triple split")
        between(f, [edge(x, y) for x, y in combinations(empty, 2)], split, split)
    for z, mask in enumerate(masks):
        degree = 9 - mask.bit_count()
        between(f, [edge(z, y) for y in vertices if y != z], degree, degree)
        for u, low_row in enumerate(low):
            # A low-high red pair holds two red pages, a blue pair three red
            # common neighbours. The fixed common vertices in A count first.
            cap = 3 - ((mask >> u) & 1) - (mask & low_row).bit_count()
            variables = [edge(z, y) for y in vertices if y != z and masks[y] & (1 << u)]
            between(f, variables, max(0, cap - residual[u]), cap)
            if split is not None and z in empty:
                count = thresholds(f, variables, 3)
                f.clause(count[2])
                slack = f.variable()
                empty[z].append(slack)
                f.clause(slack, count[3])

    for x, y in pairs:
        common_low = (masks[x] & masks[y]).bit_count()
        common = []
        for h in vertices:
            if h in (x, y):
                continue
            a, b = edge(x, h), edge(y, h)
            both = f.variable()
            f.clause(-a, -b, both)
            f.clause(-both, a)
            f.clause(-both, b)
            common.append(both)
        color = edge(x, y)
        upper(f, common, 4 - common_low)
        upper(f, common, 2 - common_low, color)
        if split is not None and (x in empty or y in empty):
            # At an empty vertex the sole unit of slack lies on a blue
            # spine. The two endpoints of an empty-empty pair share its flag.
            count = thresholds(f, common, 4)
            f.clause(count[2])
            f.clause(color, count[3])
            slack = f.variable()
            f.clause(-slack, -color)
            f.clause(color, slack, count[4])
            for z in (x, y):
                if z in empty:
                    empty[z].append(slack)
        if masks[x] == masks[y]:
            lex_ge(f, [(edge(x, h), edge(y, h)) for h in vertices if h not in (x, y)])
    if split is not None:
        for slacks in empty.values():
            upper(f, slacks, 1)
    return f
