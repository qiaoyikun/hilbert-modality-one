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
Counts.count_at_most_one Counts.counts
MainResults.threshold MainResults.one_parameter MainResults.embedding_bound
MainResults.terminal_formula MainResults.terminal_cases MainResults.terminal_one_iff MainResults.binary_terminal
MainResults.quadratic_threshold MainResults.conditional_limits
ScalarTail.chain_of_power ScalarTail.Chain.graded ScalarTail.scalar_tail""".split()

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
Counts.counts:Counts.sparseKey
classificationStatement:MainResults.terminal_formula
MainResults.quadratic_threshold:MainResults.terminal_formula
MainResults.terminal_formula:classificationStatement
MainResults.terminal_formula:Pencil.finite_orbit_fiber
MainResults.quadratic_threshold:classificationStatement
ScalarTail.Chain.graded:classificationStatement""".split()
# Follow values and types, rather than inferring independence from file names.
terminal = closures["MainResults.terminal_formula"]
shape = "TerminalGeometry.Terminal.Shape."
quadrics = "TerminalGeometry.Terminal.Quadrics."
for name in [shape + s for s in ("uniform_formula", "uniform_saving", "plane_saving",
                                  "ternary_saving", "higher_test", "zero_iff")] + [
        quadrics + s for s in ("two_drops", "distinct_cost", "repeated_cost")
        ] + ["TerminalGeometry.Coordinates.Leading.plane"]:
    assert name in terminal, name
print("Terminal proof reaches both quadratic weight bounds, the plane estimate and the higher test.")
earlier = """classificationStatement intrinsicFiniteClassification OneTemplate.lower
Pencil.finite_orbit_fiber Pencil4.upper Pencil4.dualUpper Ternary.Net.Extension.short
PlaneCubic.one PlaneCubic.nine Binary.Lifting.ShortPair.shortUpper Binary.Lifting.short
Binary.Four.plateau""".split()
for name in earlier:
    assert prefix + name in edges, name
    assert prefix + name not in terminal, name
    assert prefix + name not in closures["MainResults.terminal_one_iff"], name
print("The terminal proof is independent of the finite and modality-one classifications")
print("and of the separate upper bounds for the eight equality profiles.")
for row in ("Binary.Lifting.Strip.upperRowB", "Rows.upperRowD",
            "Quartet.Tail.upperRowF", "Ternary.Pencil.upperRowG"):
    assert prefix + row in closures["classificationStatement"], row
    assert prefix + "MainResults.terminal_formula" in reachable(prefix + row), row
print("Rows B, D, F and G each reach the terminal formula.")

# The examples have their own proofs, even when the article uses a
# small case of the pencil count in the argument for the formula.
core = ("classificationStatement", "intrinsicFiniteClassification", "MainResults.terminal_formula")
examples = {
    "Terminal.Flow.monomial_dimension": ["Terminal.Flow.derivationCoordinates"],
    "Terminal.Paired.powers_coordinate": ["Terminal.Paired.dual_coordinate"],
    "BinaryPencil.law_dimensions": ["Terminal.Flow.stabilizer_dimension"],
    "BinaryPencil.project_arrow": [],
    "BinaryPencil.dual_eq": [],
    "BinaryPencil.square_criterion": [],
    "BinaryPencil.real_obstruction": ["BinaryPencil.project_fiber"],
    "TernaryCubic.definition_fields": ["Terminal.Paired.dual_form_iff"],
    "TernaryCubic.eight_singular": [],
    "TernaryCubic.Input.dual_classify_iff": [
        "TernaryCubic.Input.classify_iff", "TernaryCubic.Input.rank_correct",
        "TernaryCubic.Input.recover_correct", "TernaryCubic.Vertex.signature"],
    "Segre.Four.ternary_count": [],
    "Segre.Four.score_complete": ["Congruence.symmetrize"],
    "Segre.Four.counts": ["Congruence.square_mod", "SingularPencil.AllSingular.normal_four"],
}
for name, requirements in examples.items():
    target = "TerminalGeometry." + name
    assert kinds[target] == "theorem"
    deps = reachable(target)
    for req in requirements:
        assert "TerminalGeometry." + req in deps, (name, req)
    for root in core:
        assert prefix + root not in deps and target not in closures[root], (name, root)
print("No dependency in either direction between the selected examples and the three main proofs.")
print("Checked derivation coordinates, polarization, the signed and plane cubic calculations,")
print("the rank and Hessian tests, congruence and the singular four-variable reduction.")

# The standalone exact-two theorem and the proof used by the bundle differ.
bundle = closures["fiveStatements"]
assert prefix + "ClassificationStatement.exactTwoStatement" in bundle
assert prefix + "exactTwoStatement" not in bundle
for name in ("Narrow.Drop.outside", "Tower.Interior.exact"):
    assert prefix + name in closures["exactTwoStatement"]
for name in ("TerminalGeometry.Presentation.continuum_iff_modality",
             "TerminalGeometry.Presentation.correspondence",
             "TerminalGeometry.classification"):
    assert kinds[name] == "theorem", name

# Tie the printed dependency table to the compiled declarations.
options = argv[2:]
if options == ["--check-report"]:
    options = []
    report = Path(__file__).resolve().parents[1] / "sections" / "verification.tex"
    text = report.read_text()
    rows = re.findall(r"\\lean\{([\w.]+)\} & ([\d,]+) & ([\d,]+)\\\\", text)
    assert len(rows) == len({r for r, _, _ in rows}) == 14
    flat = " ".join(text.split())
    for value, label in [
        (len(files), "library files"),
        (sum(len(f.read_bytes().splitlines()) for f in files), "physical lines"),
        (len(kinds), "distinct safe declarations"),
        (entries["theorem"], "theorem entries"),
        (entries["theorem"] - counts["theorem"], "repeated copies"),
        (counts["theorem"], "distinct theorem names"),
        (counts["definition"], "definitions"), (counts["other"], "entries of other kinds")
    ]:
        assert re.search(r"(?<![\d,])" + f"{value:,} {label}", flat), label
    for r in ["intrinsicFiniteClassification", "MainResults.quadratic_threshold",
              "ScalarTail.Chain.graded"]:
        assert prefix + "classificationStatement" not in closures[r], r
    assert prefix + "MainResults.terminal_formula" in closures["MainResults.quadratic_threshold"]
    for r, n, t in rows:
        group = closures[r]
        assert n == f"{len(group):,}", r
        assert t == f"{sum(kinds[c] == 'theorem' for c in group):,}", r

for term in (options or pairs):
    start, finish = (prefix+x for x in term.split(":", 1))
    assert start in edges and finish in edges
    print(path(start, finish))
