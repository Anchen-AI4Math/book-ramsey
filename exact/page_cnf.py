"""DIMACS encoding of gated book-size bounds; edge variables are positive for red."""

from dataclasses import dataclass


class Formula:
    def __init__(self, edge_variables):
        self.variables = edge_variables
        self.clauses = []

    def variable(self):
        self.variables += 1
        return self.variables

    def clause(self, *literals):
        self.clauses.append(tuple(dict.fromkeys(literals)))
        return len(self.clauses)

    def write(self, path):
        with path.open("w", encoding="ascii", newline="\n") as stream:
            print("p cnf", self.variables, len(self.clauses), file=stream)
            for clause in self.clauses:
                print(*clause, 0, file=stream)


@dataclass
class Spine:
    edge: int
    sides: tuple


@dataclass
class Counter:
    threshold: int
    carry: dict
    increment: dict
    forbidden: int

    def conflict(self, active_pages):
        """LRAT antecedents under an assignment making this spine invalid."""
        count = 0
        hints = []
        for i, active in enumerate(active_pages, 1):
            if active and count < self.threshold:
                count += 1
                hints.append(self.increment[i, count])
            elif count:
                hints.append(self.carry[i, count])
        if count != self.threshold or not self.forbidden:
            raise ValueError("Alleged violation does not attain the threshold")
        return hints + [self.forbidden]


def encode_spine(formula, spine, sign, threshold):
    """q[i,j] is forced when j of the first i witnesses have both required sides."""
    if threshold < 1:
        raise ValueError("Book sizes must be positive")
    size = len(spine.sides)
    if threshold > size:
        return Counter(threshold, {}, {}, 0)
    previous = {}
    carry, increment = {}, {}
    for i, (left, right) in enumerate(spine.sides, 1):
        current = {j: formula.variable() for j in range(1, min(i, threshold) + 1)}
        for j, variable in current.items():
            if j in previous:
                carry[i, j] = formula.clause(-previous[j], variable)
            previous_count = [-previous[j - 1]] if j > 1 else []
            increment[i, j] = formula.clause(-sign * left, -sign * right,
                                              *previous_count, variable)
        previous = current
    forbidden = formula.clause(-sign * spine.edge, -previous[threshold])
    return Counter(threshold, carry, increment, forbidden)


class Domain:
    """One mask is selected. Its selector fixes every bit to the mask's value."""

    def __init__(self, formula, variables, masks):
        self.selector = {}
        self.links = {}
        for mask in masks:
            selector = formula.variable()
            self.selector[mask] = selector
            self.links[mask] = [
                formula.clause(-selector, bit if (mask >> i) & 1 else -bit)
                for i, bit in enumerate(variables)
            ]
        self.cover = formula.clause(*self.selector.values())
