"""Decide finiteness for Hilbert functions of unmarked complex local algebras.

Run e.g. python3 -B finite_type.py 1 2 2 2 1 1
Use positive entries only, starting with 1. No packages are needed.
"""
from argparse import ArgumentParser
from math import comb


def macaulay(value, degree):
    """Macaulay successor in a positive degree by greedy binomial expansion."""
    result = 0
    while value:
        if value <= degree:  # remaining digits are all ones
            return result + value
        if degree == 1:
            return result + comb(value + 1, 2)
        lo, hi = degree, degree + 1
        while comb(hi, degree) <= value:
            lo, hi = hi, 2 * hi
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if comb(mid, degree) <= value:
                lo = mid
            else:
                hi = mid
        result += comb(lo + 1, degree + 1)
        value -= comb(lo, degree)
        degree -= 1
    return result


def family(hilbert):
    """Return the finite family name, or None for a continuum. Reject non-O-sequences."""
    h = tuple(hilbert)
    if not h or h[0] != 1 or any(type(x) is not int or x < 1 for x in h):
        raise ValueError("Supply the positive integer entries beginning with 1.")
    for i in range(1, len(h) - 1):
        if h[i + 1] > macaulay(h[i], i):
            raise ValueError(f"Macaulay growth fails from degree {i} to {i+1}.")
    if h == (1,):
        return "field"
    n = h[1]
    if all(v == comb(n + i - 1, i) for i, v in enumerate(h)):
        return "full truncation"
    if h[2] == 1:
        return "one quadratic output"
    if n >= 3 and h == (1, n, comb(n + 1, 2) - 1):
        return "single quadratic relation with zero cubics"
    if h[2] == 2:
        t, s = h[2:].count(2), h[2:].count(1)
        if n == 2 and (s <= 1 or s >= 2 * t):
            return "binary quadratic"
        if n == 3 and (t == 1 or (s == 0 and t % 3 != 1)):
            return "ternary with two quadratic outputs"
        return None
    s = 0
    while h[-1 - s] == 1:
        s += 1
    head = h[:len(h) - s]
    if n == 2:
        if ((head == (1, 2, 3) and s >= 1)
                or (head == (1, 2, 3, 4) and s >= 2)
                or (head == (1, 2, 3, 2) and (s == 2 or s >= 4))):
            return "binary full quadratic layer and scalar tail"
        if h in ((1, 2, 3, 3), (1, 2, 3, 3, 3), (1, 2, 3, 3, 3, 3)):
            return "binary cubic relation through degree at most five"
    if h in ((1, 3, 4), (1, 3, 5, 7)):
        return "ternary quadratic kernel"
    if head == (1, 3, 6) and s >= 2:
        return "ternary full quadratic layer and scalar tail"
    return None


def is_finite_type(hilbert):
    return family(hilbert) is not None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("H", nargs="+", type=int)
    args = parser.parse_args()
    try:
        label = family(args.H)
    except ValueError as invalid:
        parser.error(str(invalid))
    print(f"Finite ({label})" if label else "Continuum")
