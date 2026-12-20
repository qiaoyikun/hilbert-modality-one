"""Count Hilbert functions with modality 0, 1, or at most 1. See Section 15 of the paper.

python3 -B lengths.py 3003
python3 -B lengths.py 15 --list
python3 -B lengths.py --check

Counts are standalone. Listing and checking use the local table generators.
"""
from argparse import ArgumentParser
from math import comb, isqrt
from typing import NamedTuple


class Counts(NamedTuple):
    zero: int
    one: int
    at_most_one: int


# Lengths 1 through 30, with a zero offset at index 0.
SMALL = (0, 1,1,2,3,5,8,12,16,19,22,26,27,34,36,38,40,43,45,48,50,
         54,53,55,57,60,61,65,66,67,70)
SMALL_ONE = (0, 0,0,0,0,0,0,2,3,5,5,11,7,14,13,12,14,18,19,20,18,
             22,21,22,23,25,24,26,24,27,29)
C = (20,21,14,23,12,21,22,19,12,25,14,19)


def full(length):
    """Ordered (n,e), both at least two, with binomial(n+e,e) equal to length."""
    j = 2
    while comb(2*j,j) <= length:
        lo, hi = 2*j, length
        while lo < hi:
            mid = (lo + hi)//2
            if comb(mid,j) < length:
                lo = mid + 1
            else:
                hi = mid
        if comb(lo,j) == length:
            yield j,lo-j
            if lo != 2*j:
                yield lo-j,j
        j += 1


def counts(length):
    if type(length) is not int or length < 1:
        raise ValueError("Length must be a positive integer")
    if length <= 30:
        total, one = SMALL[length], SMALL_ONE[length]
    else:
        delta = 8*(length+1)+1
        missing = int(isqrt(delta)**2 == delta)
        total = (2*length + 8 + (length % 2) + (length % 3 == 0)
                 + missing + sum(1 for _ in full(length)))
        one = (3*length+C[length%12])//4
    return Counts(total-one, one, total)


def entries(length):
    """Enumerate the finite list followed by the seven positive rows."""
    from check_threshold import finite_of_length, positive
    for h in finite_of_length(length):
        yield 0,h
    for h in positive(length):
        yield 1,h


def check():
    if not __debug__:
        raise SystemExit("Use python3 without -O")
    from modality import decision
    from validate import direct
    n_functions = 0
    for l in range(1,257):
        c = counts(l)
        seen = set()
        numbers = [0,0]
        for j,h in entries(l):
            assert h not in seen and sum(h) == l and direct(h), (l,h)
            assert decision(h).dimension == str(j), (l,j,h)
            seen.add(h)
            numbers[j] += 1
        assert c == (*numbers,len(seen)), (l,c,numbers)
        n_functions += len(seen)
    print("Lengths 1..256, functions and labels checked",n_functions)
    # Generate all such Pascal entries through 100000 by direct iteration.
    bound = 100000
    data = {}
    e = 2
    while comb(2+e,2) <= bound:
        n = 2
        while comb(n+e,n) <= bound:
            data.setdefault(comb(n+e,n),set()).add((n,e))
            n += 1
        e += 1
    missing = {n*(n+3)//2 for n in range(3,e+1)}
    for l in range(1, bound+1):
        found = list(full(l))
        assert sorted(found) == sorted(data.get(l,())), l
        if l >= 31:
            assert (isqrt(8*l+9)**2 == 8*l+9) == (l in missing)
    assert counts(3003) == (3764,2258,6022)
    print("Full truncations and quadratic correction through 100000 passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length",nargs="?",type=int)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--list",action="store_true",help="list the qualifying functions")
    group.add_argument("--check",action="store_true",help="replay the enumeration checks")
    args = parser.parse_args()
    if args.check:
        if args.length is not None:
            parser.error("Use --check without a length.")
        check()
    else:
        if args.length is None or args.length < 1:
            parser.error("Supply a positive length.")
        result = counts(args.length)
        print("length",args.length,"finite",result.zero,"one",result.one,
              "at most one",result.at_most_one)
        if args.list:
            for rank, seq in entries(args.length):
                print(rank,seq)
