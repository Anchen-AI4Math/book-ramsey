"""Check positive-hint (RUP-only) LRAT proofs against DIMACS, using only Python."""

import argparse
from pathlib import Path


def read_cnf(path):
    clauses = [None]
    header = None
    pending = []
    with path.open(encoding="ascii") as stream:
        for line in stream:
            fields = line.split()
            if not fields or fields[0] == "c":
                continue
            if fields[0] == "p":
                if header is not None or len(fields) != 4 or fields[1] != "cnf":
                    raise ValueError("Invalid DIMACS header")
                header = tuple(map(int, fields[2:]))
                continue
            if header is None:
                raise ValueError("Missing DIMACS header")
            for literal in map(int, fields):
                if abs(literal) > header[0]:
                    raise ValueError("Out-of-range variable")
                if literal:
                    pending.append(literal)
                else:
                    clauses.append(tuple(dict.fromkeys(pending)))
                    pending.clear()
    if header is None or pending or len(clauses) - 1 != header[1]:
        raise ValueError("Incorrect DIMACS clause count")
    return header[0], clauses


def replay(cnf, proof):
    variables, clauses = read_cnf(cnf)
    initial = len(clauses) - 1
    additions = 0
    empty = False
    with proof.open(encoding="ascii") as stream:
        for line in stream:
            if not line.strip() or line.startswith("c"):
                continue
            fields = line.split()
            if len(fields) >= 3 and fields[1] == "d":
                if int(fields[0]) != len(clauses) - 1 or fields[-1] != "0":
                    raise ValueError("Malformed LRAT deletion")
                for item in fields[2:-1]:
                    index = int(item)
                    if not 0 < index < len(clauses) or clauses[index] is None:
                        raise ValueError(f"Invalid deleted clause {index}")
                    clauses[index] = None
                continue
            row = list(map(int, fields))
            clause_id = row[0]
            split = row.index(0, 1)
            if clause_id != len(clauses) or row[-1] != 0 or len(row) < split + 3:
                raise ValueError(f"Malformed LRAT step {clause_id}")
            clause = tuple(row[1:split])
            hints = row[split + 1:-1]
            if any(abs(lit) > variables for lit in clause):
                raise ValueError(f"Invalid derived variable at {clause_id}")
            assigned = {-lit for lit in clause}
            if any(-lit in assigned for lit in assigned):
                raise ValueError(f"Tautological proof step {clause_id}")
            for pos, hint in enumerate(hints):
                if not 0 < hint < clause_id or clauses[hint] is None:
                    raise ValueError(f"Invalid antecedent {hint} at {clause_id}")
                source = clauses[hint]
                if any(lit in assigned for lit in source):
                    raise ValueError(f"Satisfied antecedent {hint} at {clause_id}")
                unset = [lit for lit in source if -lit not in assigned]
                if pos == len(hints) - 1:
                    if unset:
                        raise ValueError(f"Missing conflict at {clause_id}")
                elif len(unset) == 1:
                    assigned.add(unset[0])
                else:
                    raise ValueError(f"Non-unit antecedent {hint} at {clause_id}")
            clauses.append(clause)
            additions += 1
            empty |= not clause
    if not empty:
        raise ValueError("No verified empty clause")
    return {"cnf_clauses": initial, "lrat_additions": additions}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("proof", type=Path)
    arguments = parser.parse_args()
    print("VERIFIED UNSAT", replay(arguments.cnf, arguments.proof))
