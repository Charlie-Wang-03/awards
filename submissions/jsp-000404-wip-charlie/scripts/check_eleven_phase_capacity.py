"""Independent exact checks for the eleven-phase finite certificate.

Uses only Python's standard library and literal arrays read from the Lean sources.
It does not import the certificate generators or call a SAT solver. This is
complementary reproducibility evidence, not a replacement for Lean kernel checking.
"""

import argparse
import ast
from collections import Counter
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import re
import time


EXPECTED_CNF_SHA256 = "97e34261c6b703a28ba9744f678e34d46868aa97435ead92d61f055390247def"
EXPECTED_LRAT_SHA256 = "cbf26119806dbd539fc8a1d35e0603395d8d17c4e7f63781e56930662d3b3434"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def literal_array(source, name):
    """Parse a named Lean list/vector literal, rejecting nonliteral content."""
    match = re.search(r"\bdef\s+" + re.escape(name) + r"\b[^\n]*:=\s*!?\[", source)
    require(match is not None, f"No literal array for {name}")
    start = source.index("[", match.start())
    depth = 0
    for end in range(start, len(source)):
        depth += (source[end] == "[") - (source[end] == "]")
        if depth == 0:
            literal = source[start:end + 1].replace("!", "")
            require(re.fullmatch(r"[\d\s,\[\]]+", literal), f"Nonliteral array {name}")
            return ast.literal_eval(literal)
    raise ValueError(f"Unclosed array {name}")


def proper(row):
    return all(row[i] < 0 or row[i] != row[(i + 1) % 11] for i in range(11))


def maximal(row):
    return all(row[i] >= 0 or {row[(i - 1) % 11], row[(i + 1) % 11]} == {0, 1}
               for i in range(11))


def decode_row(positive, negative):
    require(0 <= positive < 2048 and 0 <= negative < 2048, "Row mask out of range")
    require(not positive & negative, "Overlapping row colours")
    return tuple(1 if positive & (1 << i) else 0 if negative & (1 << i) else -1
                 for i in range(11))


def check_rows(rows):
    catalog = set(rows)
    require(len(rows) == len(catalog) == 198, "Catalog length or uniqueness")
    require(all(proper(row) and maximal(row) for row in rows), "Nonmaximal catalog row")
    found = set()
    proper_count = 0
    for row in product((-1, 0, 1), repeat=11):
        if not proper(row):
            continue
        proper_count += 1
        if maximal(row):
            found.add(row)
        # Independently complete every proper partial row, preserving all its values.
        extension = list(row)
        for i in range(11):
            if extension[i] >= 0:
                continue
            neighbours = {extension[(i - 1) % 11], extension[(i + 1) % 11]}
            for colour in (0, 1):
                if colour not in neighbours:
                    extension[i] = colour
                    break
        require(tuple(extension) in catalog, "A partial row has no checked completion")
    require(found == catalog, "Catalog omits a maximal row")
    return {"assignments_examined": 3 ** 11, "proper_partial_rows": proper_count,
            "maximal_rows": len(found), "all_partial_rows_completed": True,
            "occupied_histogram": dict(sorted(Counter(sum(v >= 0 for v in r)
                                                       for r in rows).items()))}


def check_cover(rows, masks, weights, coordinates):
    require(len(masks) == len(set(masks)) == len(weights) == 132, "Cover size")
    require(all(0 <= mask < 2048 for mask in masks), "Cover word out of range")
    require(set(weights) == {2, 3, 6} and sum(weights) == 506, "Cover weights")
    support = [{s for s, mask in enumerate(masks)
                if all(value < 0 or ((mask >> i) & 1) == value
                       for i, value in enumerate(row))} for row in rows]
    groups = [{i for i, w in enumerate(weights) if w == 2},
              set(coordinates["mediumSlots"]), set(coordinates["highSlots"]),
              set(coordinates["high341Slots"])]
    require([len(g) for g in groups] == [22, 66, 22, 22], "Group sizes")
    require(set.union(*groups) == set(range(132)), "Group partition")
    require(all(groups[i].isdisjoint(groups[j]) for i, j in combinations(range(4), 2)),
            "Overlapping groups")
    require(all(weights[s] == w for group, w in zip(groups, (2, 3, 6, 6)) for s in group),
            "Incorrect group weights")
    long_rows = set(coordinates["longRows"])
    require(len(long_rows) == 22 and long_rows ==
            {i for i, row in enumerate(rows) if sum(v >= 0 for v in row) == 6},
            "Long row classification")
    for name, items in coordinates.items():
        require(len(items) == len(set(items)), f"Repeated coordinates in {name}")
    for i, slots in enumerate(support):
        require(sum(weights[s] for s in slots) == 12, f"Row {i} has incorrect cover weight")
        require(len(slots & groups[0]) == (6 if i in long_rows else 0), "Low orbit count")
        require(len(slots & groups[3]) in (0, 2), "Special orbit parity")
    separated_pairs = 0
    for i, j in combinations(range(198), 2):
        separated = any(a >= 0 and b >= 0 and a != b for a, b in zip(rows[i], rows[j]))
        if separated:
            separated_pairs += 1
            require(support[i].isdisjoint(support[j]), "Separated supports intersect")
    # Exhaust the possible exact residual counts for a family of at least 41 rows.
    residuals = []
    for size, count_long, missing_special, missing_medium, missing_high in product(
            range(41, 43), range(4), range(0, 23, 2), range(67), range(23)):
        missing_low = 22 - 6 * count_long
        missing_weight = 2 * missing_low + 6 * missing_special + 3 * missing_medium + 6 * missing_high
        if missing_weight != 506 - 12 * size:
            continue
        require(size == 41 and count_long == 3 and missing_special == 0 and
                missing_medium <= 2 and missing_high <= 1 and
                (missing_medium == 0 or missing_high == 0), "Residual count implication failed")
        residuals.append([size, count_long, missing_low, missing_medium, missing_high, missing_special])
    require(residuals, "Residual count check is vacuous")
    return support, {"slots": 132, "total_weight": 506, "each_row_weight": 12,
                     "group_sizes": [len(g) for g in groups],
                     "separated_pairs_checked": separated_pairs,
                     "residual_columns": ["rows", "long_rows", "missing_low", "missing_medium",
                                          "missing_high", "missing_special"],
                     "possible_residual_counts": residuals}


def check_cores(rows, cores3, cores5, obstruction_sets):
    require(len(cores3) == 66 and len(cores5) == 22 and len(obstruction_sets) == 88,
            "Core counts")
    for core in cores3 + cores5 + obstruction_sets:
        require(len(core) == len(set(core)) and all(0 <= i < 198 for i in core), "Core indices")
    require(len({frozenset(c) for c in obstruction_sets}) == 88, "Repeated obstruction")
    require({frozenset(c) for c in obstruction_sets} ==
            {frozenset(c) for c in cores3 + cores5}, "Core classification")
    shared = {(a, b): tuple(i for i in range(11)
                           if rows[a][i] >= 0 and rows[b][i] >= 0 and rows[a][i] != rows[b][i])
              for a, b in product(range(198), repeat=2)}

    def valid_triangle(a, b, c, ab, ac, bc):
        # Reconstruct the tournament order, then require the outer pair's time
        # to lie between the two consecutive-pair times. Cyclic tournaments fail.
        before = {(a, b): rows[a][ab] == (ab % 2 == 0),
                  (a, c): rows[a][ac] == (ac % 2 == 0),
                  (b, c): rows[b][bc] == (bc % 2 == 0)}
        wins = {v: 0 for v in (a, b, c)}
        times = {frozenset((a, b)): ab, frozenset((a, c)): ac, frozenset((b, c)): bc}
        for (u, v), is_before in before.items():
            wins[u if is_before else v] += 1
        if sorted(wins.values()) != [0, 1, 2]:
            return False
        left, middle, right = sorted((a, b, c), key=lambda v: -wins[v])
        outer = times[frozenset((left, right))]
        adjacent = [times[frozenset((left, middle))], times[frozenset((middle, right))]]
        return min(adjacent) <= outer <= max(adjacent)

    def allowed_first_pair(a, b, c):
        return {ab for ab, ac, bc in product(shared[a, b], shared[a, c], shared[b, c])
                if valid_triangle(a, b, c, ab, ac, bc)}

    for core in cores3:
        require(not allowed_first_pair(*core), f"Coherent three-row core: {core}")
    for a, b, c, d, e in cores5:
        require(not (allowed_first_pair(a, b, c) & allowed_first_pair(a, b, d) &
                     allowed_first_pair(a, b, e)), f"Compatible five-row core: {[a,b,c,d,e]}")
    return {"incoherent_triples": 66, "incompatible_five_row_cores": 22,
            "classified_obstruction_sets": 88, "method": "explicit shared phases and tournament order"}


def read_cnf(path):
    clauses = []
    header = None
    for line in path.read_text(encoding="ascii").splitlines():
        if not line or line.startswith("c"):
            continue
        if line.startswith("p"):
            require(header is None, "Repeated CNF header")
            kind, fmt, variables, count = line.split()
            require((kind, fmt) == ("p", "cnf"), "Invalid CNF header")
            header = int(variables), int(count)
            continue
        literals = [int(x) for x in line.split()]
        require(literals and literals[-1] == 0 and 0 not in literals[:-1], "CNF clause syntax")
        clauses.append(literals[:-1])
    require(header is not None and header[1] == len(clauses), "CNF clause count")
    require(all(0 < abs(lit) <= header[0] for clause in clauses for lit in clause), "CNF variable bound")
    return header[0], clauses


def check_cnf(rows, support, coordinates, obstruction_sets, clauses):
    expected = []
    for i, j in combinations(range(198), 2):
        if not any(a >= 0 and b >= 0 and a != b for a, b in zip(rows[i], rows[j])):
            expected.append([-i - 1, -j - 1])
    expected.extend([[-i - 1 for i in core] for core in obstruction_sets])
    coverers = lambda s: [i + 1 for i in range(198) if s in support[i]]
    expected.extend(coverers(s) for s in coordinates["high341Slots"])
    long_inputs = [i + 1 for i in coordinates["longRows"]]
    for excluded in combinations(range(22), 2):
        expected.append([lit for i, lit in enumerate(long_inputs) if i not in excluded])

    def counter(inputs, limit, offset):
        # DIMACS identifiers are 1-based. Each next prefix dominates its previous
        # prefix and increments when its current input is set.
        width = limit + 1
        for i, lit in enumerate(inputs):
            for j in range(width):
                current = offset + width * i + j
                if i:
                    expected.append([-(current - width), current])
                if j == 0:
                    expected.append([-lit, current])
                elif i:
                    expected.append([-lit, -(current - width - 1), current])
        expected.append([-(offset + width * len(inputs) - 1)])

    counter(long_inputs, 3, 199)
    missing_slots = coordinates["mediumSlots"] + coordinates["highSlots"]
    expected.extend([[287 + i, *coverers(s)] for i, s in enumerate(missing_slots)])
    counter(list(range(287, 353)), 2, 375)
    counter(list(range(353, 375)), 1, 573)
    expected.extend([[-h, -m] for h in range(353, 375) for m in range(287, 353)])
    require(clauses == expected, "Committed CNF differs from structural model")
    return {"variables": 616, "clauses": len(clauses), "exact_structural_match": True}


def check_lrat(path, variables, initial_clauses):
    """Check every supplied hint as RUP, independently of Lean's LRAT checker."""
    clauses = {i + 1: tuple(c) for i, c in enumerate(initial_clauses)}
    previous_id = len(initial_clauses)
    additions = deletions = total_hints = 0
    empty_derived = False
    for line_number, line in enumerate(path.read_text(encoding="ascii").splitlines(), 1):
        tokens = line.split()
        if not tokens or tokens[0] == "c":
            continue
        index = int(tokens[0])
        if len(tokens) > 1 and tokens[1] == "d":
            require(tokens[-1] == "0", f"LRAT deletion syntax at {line_number}")
            for item in tokens[2:-1]:
                require(int(item) in clauses, f"LRAT deletes absent clause at {line_number}")
                del clauses[int(item)]
                deletions += 1
            continue
        values = [int(x) for x in tokens[1:]]
        require(values and values[-1] == 0, f"LRAT syntax at {line_number}")
        split = values.index(0)
        new_clause, hints = values[:split], values[split + 1:-1]
        require(index > previous_id and index not in clauses, f"LRAT clause id at {line_number}")
        require(all(0 < abs(lit) <= variables for lit in new_clause), "LRAT variable bound")
        require(hints and all(h > 0 for h in hints), "Only positive RUP hints are supported")
        # Assume the new clause false, and propagate each indicated existing clause.
        assigned = {-lit for lit in new_clause}
        require(not any(-lit in assigned for lit in assigned), "Tautological addition unsupported")
        contradiction = False
        for hint_position, hint in enumerate(hints):
            require(hint in clauses, f"Absent LRAT hint {hint} at {line_number}")
            clause = clauses[hint]
            require(not any(lit in assigned for lit in clause), f"Satisfied LRAT hint at {line_number}")
            remaining = {lit for lit in clause if -lit not in assigned}
            require(len(remaining) <= 1, f"Nonunit LRAT hint at {line_number}")
            if not remaining:
                require(hint_position == len(hints) - 1, f"Hints after contradiction at {line_number}")
                contradiction = True
            else:
                assigned.update(remaining)
        require(contradiction, f"No RUP contradiction at LRAT line {line_number}")
        clauses[index] = tuple(new_clause)
        previous_id = index
        additions += 1
        total_hints += len(hints)
        empty_derived |= not new_clause
    require(empty_derived, "LRAT did not derive the empty clause")
    return {"status": "passed", "rup_additions": additions, "deleted_clauses": deletions,
            "unit_propagation_hints": total_hints, "empty_clause_derived": empty_derived}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--skip-lrat", action="store_true", help="Explicitly omit independent RUP replay")
    args = parser.parse_args()
    started = time.perf_counter()
    source_dir = args.project / "JSP000404Research"
    paths = {name: source_dir / name for name in
             ("ElevenPhaseData.lean", "ElevenPhaseCores.lean", "ElevenPhaseCNFModel.lean",
              "ElevenPhaseCertificate/packing.cnf", "ElevenPhaseCertificate/packing.lrat")}
    texts = {name: path.read_text(encoding="utf-8") for name, path in paths.items() if name.endswith(".lean")}
    data, cores, model = (texts[name] for name in
                          ("ElevenPhaseData.lean", "ElevenPhaseCores.lean", "ElevenPhaseCNFModel.lean"))
    positive, negative, slots, weights = (literal_array(data, name) for name in
                                         ("positiveMask", "negativeMask", "slotMask", "slotWeight"))
    require(len(positive) == len(negative) == 198, "Row mask lengths")
    rows = [decode_row(p, n) for p, n in zip(positive, negative)]
    coordinates = {name: literal_array(model, name) for name in
                   ("longRows", "mediumSlots", "highSlots", "high341Slots")}
    cores3, cores5 = (literal_array(cores, name) for name in ("core3", "core5"))
    obstruction_sets = literal_array(model, "obstructionSets")
    report = {"scope": "Independent finite evidence; Lean remains the proof authority",
              "sources_sha256": {name: sha256(path) for name, path in paths.items()},
              "checker_sha256": sha256(Path(__file__)), "rows": check_rows(rows)}
    support, report["cover"] = check_cover(rows, slots, weights, coordinates)
    report["cores"] = check_cores(rows, cores3, cores5, obstruction_sets)
    cnf_path, lrat_path = (paths[f"ElevenPhaseCertificate/packing.{ext}"] for ext in ("cnf", "lrat"))
    require(sha256(cnf_path) == EXPECTED_CNF_SHA256, "CNF hash differs from pinned checkpoint")
    require(sha256(lrat_path) == EXPECTED_LRAT_SHA256, "LRAT hash differs from pinned checkpoint")
    variables, clauses = read_cnf(cnf_path)
    require(variables == 616, "CNF variable count")
    report["cnf"] = check_cnf(rows, support, coordinates, obstruction_sets, clauses)
    report["lrat"] = ({"status": "skipped_by_explicit_option"} if args.skip_lrat else
                       check_lrat(lrat_path, variables, clauses))
    report["status"] = "finite_checks_passed_lrat_skipped" if args.skip_lrat else "all_checks_passed"
    report["elapsed_seconds"] = round(time.perf_counter() - started, 3)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"status": report["status"], "output": str(args.output),
                      "elapsed_seconds": report["elapsed_seconds"]}))


if __name__ == "__main__":
    main()
