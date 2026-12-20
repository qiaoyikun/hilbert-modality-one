"""Run from HilbertModality after Dependencies.lean. Python 3.9+, standard library."""
from collections import Counter, defaultdict, deque
from pathlib import Path
from sys import argv
import re

prefix = "HilbertModality."
roots = """admissibilityStatement finitenessCriterion presentationStatement transportShift
familyThresholds Fibers.decomposition Fibers.transversal Infinitesimal.upper Infinitesimal.intrinsic
intrinsicFiniteClassification OneTemplate.lower OneTemplate.modality remainingCases residualBounds higherModalityBounds classificationStatement
exactTwoStatement fiveStatements Examples.filteredExample Counts.count_one
Counts.count_at_most_one Counts.counts""".split()

def short(c):
    return c.removeprefix(prefix)

def reachable(c):
    seen, todo = set(), [c]
    while todo:
        a = todo.pop()
        if a not in seen:
            seen.add(a)
            todo.extend(edges[a])
    return seen

def path(a, b):
    todo = deque([a])
    prev = {a: None}
    while todo:
        c = todo.popleft()
        if c == b:
            v = []
            while c is not None:
                v.append(short(c))
                c = prev[c]
            return " -> ".join(reversed(v))
        for d in sorted(edges[c]):
            if d not in prev:
                prev[d] = c
                todo.append(d)
    return f"No path from {short(a)} to {short(b)}"

entries, kinds, edges = Counter(), {}, {}
modules = defaultdict(set)
for row in Path(argv[1]).read_text(encoding="utf-8").splitlines():
    mod, name, kind, typ, body = row.split("\t")
    modules[mod].add(name)
    entries[kind] += 1
    assert kind == kinds.setdefault(name, kind) and kind != "axiom"
    refs = set(typ.split()) | set(body.split())
    assert refs == edges.setdefault(name, refs)
assert all(out <= edges.keys() for out in edges.values())
files = [Path("HilbertModality.lean")] + sorted(Path("HilbertModality").rglob("*.lean"))
assert {".".join(f.with_suffix("").parts) for f in files} == set(modules) | {'HilbertModality'}
counts = Counter(kinds.values())
print("Imported project modules:", len(files))
print("Physical source lines, including the root, comments and blanks:",
      sum(len(f.read_bytes().splitlines()) for f in files))
print("Check scripts (separate):", len(list(Path("Checks").glob("*.lean"))))
print("Safe entries by kind:", *sorted(entries.items()))
print("Distinct safe names:", len(kinds), *sorted(counts.items()))
print("Reachability in project types and bodies, counting the root")
print(f"{'root':36s} {'names':>6s} {'thms':>6s}")
closures = {}
for r in roots:
    names = closures[r] = reachable(prefix+r)
    nt = sum(kinds[c] == "theorem" for c in names)
    print(f"{r:36s} {len(names):6d} {nt:6d}")

targets = """Fibers.decomposition Fibers.transversal Fibers.parameter_bound transportShift
Infinitesimal.upper Infinitesimal.intrinsic Pencil.finite_orbit_fiber Rows.Valid Rows.polynomial_count
finiteClassification OneTemplate.lower classificationStatement Counts.sparseKey""".split()
print("Selected reachable names (not a test of logical necessity)")
for t in targets:
    assert prefix+t in edges
for r in roots:
    print(r + ":", " ".join(t for t in targets if t != r and prefix+t in closures[r]) or "-")
pairs = """classificationStatement:presentationStatement
classificationStatement:OneTemplate.lower
classificationStatement:remainingCases
classificationStatement:lower_at_first
classificationStatement:residualBounds
classificationStatement:higherModalityBounds
classificationStatement:classification_iff_higher
classificationStatement:classification_of_bounds
classificationStatement:exactTwoStatement
fiveStatements:presentationStatement
intrinsicFiniteClassification:lower_at_first
intrinsicFiniteClassification:classificationStatement
intrinsicFiniteClassification:rowA_lower
intrinsicFiniteClassification:Rows.polynomial_count
intrinsicFiniteClassification:f9_finite
classificationStatement:Infinitesimal.intrinsic
classificationStatement:Infinitesimal.lower
classificationStatement:Infinitesimal.fromLaw
classificationStatement:modalityAtMost_of_polynomial_tables
classificationStatement:Rows.countRows
classificationStatement:Pencil.finite_orbit_fiber
Counts.counts:Counts.sparseKey""".split()
# Tie the printed dependency table to the compiled declarations.
options = argv[2:]
if options == ["--check-report"]:
    options = []
    report = Path(__file__).resolve().parents[1] / "sections" / "verification.tex"
    rows = re.findall(r"\\lean\{([\w.]+)\} & ([\d,]+) & ([\d,]+)\\\\", report.read_text())
    assert len(rows) == len({r for r, _, _ in rows}) == 10
    for r, n, t in rows:
        group = closures[r]
        assert n == f"{len(group):,}", r
        assert t == f"{sum(kinds[c] == 'theorem' for c in group):,}", r

for term in (options or pairs):
    start, finish = (prefix+x for x in term.split(":", 1))
    assert start in edges and finish in edges
    print(path(start, finish))
