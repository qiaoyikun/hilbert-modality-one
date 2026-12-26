"""Decide the threshold one for unmarked local complex algebras.

Give the nonzero Hilbert function of actual powers, including the initial 1.
For example: python3 -B modality.py 1 3 3 2 2
Use --terminal for the exact modality with full growth up to the last degree.
Only the Python 3 standard library is needed.
"""
from argparse import ArgumentParser
from math import comb
from typing import NamedTuple


class Decision(NamedTuple):
    dimension: str  # "0", "1", "2", or ">=2". The last is a bound only.
    route: str

    @property
    def at_most_one(self):
        return self.dimension in ("0", "1")


def successor(a, j):
    """Macaulay growth in positive degree j. Arguments must be positive."""
    out = 0
    while a > j:
        if j == 1:
            return out + comb(a + 1, 2)
        # Find the number of extra boxes over j by binary search.
        lo, hi = 0, 1
        while comb(j + hi, j) <= a:
            lo, hi = hi, 2 * hi
        while hi > lo + 1:
            mid = (lo + hi) // 2
            if comb(j + mid, j) <= a:
                lo = mid
            else:
                hi = mid
        a -= comb(j + lo, j)
        out += comb(j + lo + 1, j + 1)
        j -= 1
    return out + a


def _profile(hilbert):
    """Validate H and return its entries, first defect and terminal value if defined."""
    h = tuple(hilbert)
    if not h or h[0] != 1 or any(type(x) is not int or x < 1 for x in h):
        raise ValueError("Use positive integers beginning with 1.")
    for j in range(1, len(h) - 1):
        if h[j+1] > successor(h[j], j):
            raise ValueError(f"Macaulay growth fails in degree {j+1}.")
    e = len(h) - 1
    if e < 2:
        return h, None, None
    n = h[1]
    d = next((j for j in range(2, e+1) if h[j] < comb(n+j-1, j)), None)
    if d is not None and d < e:
        return h, d, None
    q = h[e]
    r = comb(n+e-1, e) - q
    return h, d, max(0, q*r + 1 - n*n)  # Theorem 3.8


def terminal_modality(hilbert):
    """Exact modality for last degree >= 2 and all earlier layers full.

    Return None outside this range. Reject inadmissible inputs with ValueError.
    """
    return _profile(hilbert)[2]


def _terminal_route(h, d):
    """Keep the original cross-references in the threshold table."""
    if d is None:
        return "Lemma 13.1"
    if d == 2:
        return "Lemma 13.2" if h[2] == 1 else "Proposition 4.2"
    if h[1] >= 3:
        return "Theorem 12.1"
    if d == 3:
        return {1: "Lemma 5.3", 2: "Theorem 6.1", 3: "Theorem 7.1"}[h[3]]
    return "Theorem 5.1"


def decision(hilbert):
    """Return the proven threshold and proof route. Reject inadmissible data."""
    h, d, mu = _profile(hilbert)
    e = len(h) - 1
    if e == 0:
        return Decision("0", "Theorem 14.1, field")
    if e == 1:
        return Decision("0", "Lemma 13.1")
    if mu is not None:
        return Decision(str(mu) if mu <= 1 else ">=2", _terminal_route(h, d))

    # The first defect now strictly precedes the last degree.
    n = h[1]
    if h[2] == 1:
        return Decision("0", "Lemma 13.2")

    s = 0
    while h[e-s] == 1:
        s += 1
    head = h[:e+1-s]
    k = e - s
    if h[2] == 2:
        if n == 2:
            return Decision("1" if 2 <= s <= 2*k-3 else "0", "Theorem 4.1")
        if n == 3:
            if k == 2 or (s == 0 and k % 3 != 2):
                return Decision("0", "Sections 10 and 11")
            if (k, s) in {(3, 1), (4, 2)} or 3 <= s <= 2*k-7:
                return Decision("2", "Theorem 11.4")
            return Decision("1", "Sections 10 and 11")
        if n == 4 and (k == 2 or s == 0):
            return Decision("1", "Sections 10 and 11")
        return Decision(">=2", "Sections 10 and 11")

    if n == 2:
        if d == 3:
            if h[3] == 1:
                return Decision("0", "Lemma 5.3")
            if h[3] == 2:
                if k == 3:
                    return Decision("1" if s in (1, 3) else "0", "Theorem 6.1")
                excluded = (3 <= s <= 2*k-8 or s == 2*k-6 or
                            (k, s) in {(5, 1), (5, 2), (5, 3), (7, 2)})
                return Decision(">=2" if excluded else "1", "Theorem 6.1")
            m, b = head[2:].count(3), head[2:].count(2)
            if b == s == 0:
                return Decision("0" if m <= 4 else "1", "Theorem 7.1")
            if b == 0:
                ok = s >= 2 and (m == 2 or (m == 3 and s != 3))
            elif b == 1:
                ok = m == 2 and s >= 2
            else:
                ok = m == 2 and s == 0 and b != 3
            return Decision("1" if ok else ">=2", "Theorem 7.1")
        if head == (1, 2, 3, 4):
            return Decision("0", "Theorem 5.1")
        if head == (1, 2, 3, 4, 5):
            return Decision("1", "Theorem 5.1")
        if d == 4 and e <= 7 and all(x == 4 for x in h[4:]):
            return Decision("1", "Theorem 5.1")
        return Decision(">=2", "Theorem 5.1")

    if n == 3 and h[2] < 6:
        if h == (1, 3, 5, 7):
            return Decision("0", "Theorem 8.1")
        if head == (1, 3, 3) or h in {(1, 3, 4, 5), (1, 3, 5, 7, 9)}:
            return Decision("1", "Sections 8 and 9")
        return Decision(">=2", "Sections 8 and 9")
    if head == (1, 3, 6):
        return Decision("0", "Theorem 12.1")
    if h == (1, 4, 9, 16):
        return Decision("1", "Theorem 12.1")
    return Decision(">=2", "Theorem 12.1")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--terminal", action="store_true",
                        help="give the exact value for a terminal profile (Theorem 3.8)")
    parser.add_argument("H", nargs="+", type=int)
    args = parser.parse_args()
    try:
        if args.terminal:
            mu = terminal_modality(args.H)
            if mu is None:
                parser.error("--terminal requires last degree >= 2 and all earlier layers full.")
            print(f"Modality {mu} (Theorem 3.8)")
        else:
            result = decision(args.H)
            print(f"Modality {result.dimension} ({result.route})")
    except ValueError as invalid:
        parser.error(str(invalid))
