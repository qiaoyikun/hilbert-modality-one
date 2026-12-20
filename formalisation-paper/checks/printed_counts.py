"""Check the seven series and initial table in the mathematical paper,
and the period and counting formulas in both papers, against the generators.
This finite check concerns transcription through length 256.

The optional positional argument is the path to the trusted companion's
Python modules. Use python3 -B with assertions enabled.
"""
import sys
import re
from collections import Counter
from math import comb, isqrt
from pathlib import Path

if not __debug__ or len(sys.argv) > 2:
    raise SystemExit("Use python3 -B printed_counts.py [path-to-companion-checks]")
here = Path(__file__).resolve().parents[1]
checks = Path(sys.argv[1]) if len(sys.argv) == 2 else here.parent / "computations"
sys.dont_write_bytecode = True
sys.path.insert(0, str(checks.resolve(strict=True)))
from lengths import entries
from validate import letter

MAX = 256
tex = (here.parent / "manuscript/sections/14-counts.tex").read_text(encoding="utf-8")
report = (here / "sections/enumeration.tex").read_text(encoding="utf-8")


def expand(expr):
    """Parse this paper's notation for sums of fractions of monomials.

    Each denominator factor D_j divides a term by (1-q^j). The parser
    accepts only explicit signed terms and never evaluates input code.
    """
    expr = expr.replace(r"\displaybreak[1]", "").replace(r"\\", "").replace("&", "")
    expr = re.sub(r"\s+", "", expr).rstrip(",.")
    expr = re.sub(r"q\^\{(\d+)\}", r"q^\1", expr)
    result = [0] * (MAX + 1)
    while expr:
        term = re.match(r"([+-]?)(?:\\frac\{([+0-9q^]+)\}\{((?:D_\d+)+)\}|(\d*q\^\d+))", expr)
        if not term:
            raise ValueError(expr)
        sign, numerator, denominator, mono = term.groups()
        expr = expr[term.end():]
        c = [0] * (MAX + 1)
        for item in (numerator or mono).split("+"):
            a, b = item.split("q^")
            c[int(b)] += int(a or 1) * (-1 if sign == "-" else 1)
        for step in map(int, re.findall(r"D_(\d+)", denominator or "")):
            assert step > 0
            for i in range(step, MAX + 1):
                c[i] += c[i-step]
        result = [x+y for x, y in zip(result, c)]
    return result


parts = re.split(r"S_\{\\mathrm ([A-G])\}\s*&=", tex.split(r"\end{align*}", 1)[0])[1:]
assert parts[::2] == list("ABCDEFG")
series = {row: expand(expr) for row, expr in zip(parts[::2], parts[1::2])}
table = {key: [] for key in ("g", "a")}
for key, row in re.findall(r"\$([ga])_\\ell\$\s*((?:&\d+){10})\\\\", tex):
    table[key].extend(map(int, row[1:].split("&")))
assert all(len(row) == 30 for row in table.values())
residues = list(map(int, re.search(r"c_\{11\}\)=\(([0-9,]+)\)", tex)[1].split(",")))
assert len(residues) == 12
assert residues == list(map(int, re.search(r"c_\{11\}\)=\(([0-9,]+)\)", report)[1].split(",")))

# Keep the literal right sides tied to the two expressions evaluated below.
def check_formulas(source, finite, combined):
    compact = "".join(source.replace(r"\ ", "").split())
    assert r"g_{\ell+12}=g_\ell+9" in compact
    assert r"4g_\ell=3\ell+c_{\ell\bmod12}" in compact
    for key, core in [("f", finite), ("a", combined)]:
        assert key + r"_\ell&=" + core + r"+B(\ell)+Q(\ell)" in compact

check_formulas(tex,
    r"\ell+5+\left\lfloor\frac{\ell-3}{4}\right\rfloor+[2\mid\ell\text{and}6\nmid\ell]",
    r"2\ell+8+[\ell\text{odd}]+[3\mid\ell]")
check_formulas(report,
    r"\ell+5+\floor{\frac{\ell-3}{4}}+\ind{2\mid\ell,6\nmid\ell}",
    r"2\ell+8+\ind{\ell\mathrm{odd}}+\ind{3\mid\ell}")

# Use independent loops to count ordered interior positions, with their
# symmetry retained even at lengths admitting a second representation.
pairs = Counter()
for n in range(2, MAX+1):
    for e in range(2, MAX+1):
        length = comb(n+e, e)
        if length > MAX:
            break
        pairs[length] += 1
totals = []
seen = set()
for n in range(1, MAX+1):
    counts = Counter()
    for rank, h in entries(n):
        assert sum(h) == n and h not in seen and rank in (0, 1)
        seen.add(h)
        counts[letter(h) if rank else "finite"] += 1
    for row, coeffs in series.items():
        assert coeffs[n] == counts[row], (row, n, coeffs[n], counts[row])
    f, a = counts["finite"], sum(counts.values())
    g = a - f
    totals.append((f, g, a))
    if n <= 30:
        assert (g, a) == (table["g"][n-1], table["a"][n-1])
    if n >= 31:
        assert 4*g == 3*n + residues[n % 12]
    correction = pairs[n] + (isqrt(8*n+9)**2 == 8*n+9)
    p = n + 5 + (n-3)//4 + (n % 2 == 0 and n % 6 != 0) + correction
    q = 2*n + 8 + n % 2 + (n % 3 == 0) + correction
    if n >= 16:
        assert f == p + (n == 16)
    if n >= 30:
        assert a == q + (n == 30)
    if n >= 42:
        assert g - totals[n-13][1] == 9 - (n == 42)

# Check the twelve starting residues used to add the two counts.
starts = re.findall(r"^([pg]_\\ell(?:\+g_\\ell)?)\s*((?:&\d+){12})", tex, re.M)
assert [name for name, _ in starts] == [r"p_\ell", r"g_\ell", r"p_\ell+g_\ell"]
for label, row in starts:
    values = list(map(int, row[1:].split("&")))
    expected = []
    for n in range(31, 43):
        f, g, _ = totals[n-1]
        p = f - pairs[n] - (isqrt(8*n+9)**2 == 8*n+9)
        expected.append((p if "p" in label else 0) + (g if "g" in label else 0))
    assert values == expected
assert totals[34] == (51, 31, 82) and pairs[35] == 2
assert len(seen) == 68005
print("Printed TeX verified against 68005 listed functions through length 256")
print("1792 row coefficients, 60 initial entries, 36 starting entries and 12 residue corrections agree")
print("Finite and combined formulas, preceding failures, recurrence and length 35 agree")
