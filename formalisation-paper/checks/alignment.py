"""Compare the two proof indexes and the A–G table with Dependencies.lean output.

Optional second argument: the main mathematical manuscript's main.aux, from
a fresh LaTeX build. This also checks the printed result numbers.
"""
import re
import sys
from pathlib import Path

if not __debug__ or len(sys.argv) not in (2, 3):
    raise SystemExit("Use python3 -B alignment.py references.tsv [manuscript/main.aux]")

report = Path(__file__).resolve().parents[1] / "sections"
main = report.parents[1] / "manuscript" / "sections"
prefix = "HilbertModality."
intro = (report / "introduction.tex").read_text(encoding="utf-8")
appendix = (main / "appendix-d-lean.tex").read_text(encoding="utf-8")
rows = (report / "classification.tex").read_text(encoding="utf-8")
proofs = re.findall(r"^.+? & (.+?) & \\lean\{([\w.]+)\}\\\\$", intro, re.M)
index = re.findall(r"^(.+?) & \\leanname\{([\w.]+)\}\\\\$", appendix, re.M)
assert len(proofs) == len(index) == 12, "Expected twelve entries in each proof index"
names = [name for _, name in proofs]
assert len(set(names)) == len(names) and names == [name for _, name in index], names

# The columns record project references, not the full expressions.
types, bodies, owners = {}, {}, {}
for line in Path(sys.argv[1]).read_text(encoding="utf-8").splitlines():
    module, name, kind, typ, body = line.split("\t")
    if not name.startswith(prefix):
        continue
    key = name.removeprefix(prefix)
    bodies[key] = set(body.split())
    if kind == "theorem":
        types[key] = set(typ.split())
        owners[key] = module.removeprefix(prefix).replace(".", "/") + ".lean"

for name in names:
    assert name in types, f"No compiled library theorem {name}"
assert types["fiveStatements"] == {prefix + "FiveStatements"}
targets = bodies["FiveStatements"]
assert len(targets) == 5
for name in names[:5]:
    assert len(types[name]) == 1 and types[name] <= targets, (name, types[name])
assert set.union(*(types[name] for name in names[:5])) == targets, names[:5]

upper = re.findall(r"^([A-G]) & \\lean\{([\w.]+)\} & \\file\{([^}]+)\}\\\\$", rows, re.M)
assert [row for row, _, _ in upper] == list("ABCDEFG"), upper
for row, name, file in upper:
    assert owners[name] == file, (row, name, file, owners[name])
    assert {prefix + "row" + row, prefix + "ModalityAtMost"} <= types[name], (row, name)
print("Both proof indexes agree on 12 library theorems and the five original targets.")
print("Rows A–G agree with the compiled upper-bound types and their source modules.")

if len(sys.argv) == 3:
    aux = Path(sys.argv[2]).read_text(encoding="utf-8")
    numbers = dict(re.findall(r"^\\newlabel\{([^}]+)\}\{\{([^}]+)\}", aux, re.M))
    abbrev = {"thm": "Thm", "prop": "Prop", "lem": "Lem", "cor": "Cor"}
    for (printed, name), (entry, _) in zip(proofs, index):
        labels = re.findall(r"\\ref\{([^}]+)\}", entry)
        expected = ", ".join(abbrev[label.split(":")[0]] + r".\ " + numbers[label]
                             for label in labels)
        assert labels and printed == expected, (name, printed, expected)
    print("The report's result numbers agree with the typeset mathematical manuscript.")
