"""Read-only comparison against the manuscript's portable checks, Python 3.10+.

Run with python3 -B Checks/compare.py /path/to/computations.
The argument must be the trusted computations directory. Its arithmetic modules are imported.
"""
import csv
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if len(sys.argv) != 2 or not __debug__:
    raise SystemExit("Use python3 -B Checks/compare.py PATH_TO_BUNDLE_CHECKS with assertions on")
sys.dont_write_bytecode = True
checks = Path(sys.argv[1]).resolve(strict=True)
sys.path.insert(0, str(checks))
from crosscheck import capacity
from lengths import entries
from modality import decision
from validate import letter


def lean(mode, data=""):
    p = subprocess.run(["lake", "env", "lean", "--run", "Checks/Arithmetic.lean", mode],
                       cwd=ROOT, input=data, capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError(p.stdout + p.stderr)
    return p.stdout.splitlines()


def dimension(tag):
    if tag in {"field", *(f"F{i}" for i in range(1, 13))}:
        return "0"
    if tag in tuple("ABCDEFG"):
        return "1"
    if tag in ("2", ">=2"):
        return tag
    raise ValueError(tag)


lines = lean("growth")
growth = [tuple(map(int, line.split())) for line in lines]
assert len(growth) == 2048
assert {(i, h) for i, h, _ in growth} == {(i, h) for i in range(1, 33) for h in range(1, 65)}
for i, h, raised in growth:
    assert capacity(i, h) == raised, (i, h, raised)
print("Macaulay vs lexicographic extension counts: 2048 pairs", flush=True)

with (checks / "through-15.tsv").open(encoding="utf-8") as file:
    rows = list(csv.DictReader(file, delimiter="\t"))
expected = {r["H"]: (r["modality"], r["positive_row"]) for r in rows}
lines = lean("table")
small = dict(line.split("\t") for line in lines)
assert len(rows) == len(lines) == len(small) == 762
assert set(small) == set(expected)
for key, tag in small.items():
    value = dimension(tag)
    assert expected[key] == (value, tag if value == "1" else "-"), (key, tag, expected[key])
print("Through length 15: all 762 keys, threshold labels and positive rows agree", flush=True)


def compare(batch):
    result = lean("stream", "".join(",".join(map(str, h)) + "\n" for h in batch))
    assert len(result) == len(batch)
    for (h, expected_value), tag in zip(batch.items(), result):
        assert dimension(tag) == expected_value, (h, expected_value, tag)
        if expected_value == "1":
            assert letter(h) == tag, (h, letter(h), tag)
    return set(result)


edge = {}
for k in range(3, 121):
    for s in {0, 1, 2, 3, 4, 5, k-2, *range(2*k-8, 2*k-1)}:
        if s < 0:
            continue
        for prefix in [(1, 2) + (2,)*(k-1), (1, 2, 3) + (2,)*(k-2),
                       (1, 3) + (2,)*(k-1), (1, 4) + (2,)*(k-1)]:
            h = prefix + (1,)*s
            edge[h] = decision(h).dimension
assert len(edge) == 6512
compare(edge)
print("Rows A, B, E, F through k = 120: all 6512 boundary inputs agree", flush=True)

listed = {h: str(j) for length in range(1, 257) for j, h in entries(length)}
assert len(listed) == 68005
matched = compare(listed)
assert matched == {"field", *(f"F{i}" for i in range(1, 13)), *"ABCDEFG"}
print("Lengths 1–256: all 68005 listed functions agree, covering field, F1–F12 and A–G")
