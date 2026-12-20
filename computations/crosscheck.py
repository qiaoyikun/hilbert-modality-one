"""Lexicographic enumeration and the finite-row generator."""
from functools import lru_cache
from itertools import islice
from math import comb


def lex_words(degree, n):
    # Variable indices 0,..,n-1 in weakly decreasing order.
    if not degree:
        yield ()
        return
    for j in range(n):
        for v in lex_words(degree - 1, j + 1):
            yield (j,) + v


@lru_cache(None)
def capacity(i, h):
    # An extension is allowed just when its largest divisor is standard.
    return sum(1 + w[-1] for w in islice(lex_words(i, h), h))


def admissible(prefix, remaining):
    yield prefix
    upper = remaining if len(prefix) == 1 else min(
        remaining, capacity(len(prefix) - 1, prefix[-1]))
    for x in range(1, upper + 1):
        yield from admissible(prefix + (x,), remaining - x)


def finite_of_length(length):
    """Generate whole functions by length. The first family absorbs e=1 or n=1."""
    if length == 1:
        yield (1,)
        return
    for n in range(1, length):
        yield (1, n) + (1,) * (length - n - 1)
        if n >= 3 and n * (n + 3) == 2 * length:
            yield (1, n, length - n - 1)
        if n >= 2:
            d = 2
            while comb(n+d, n) < length:
                d += 1
            if comb(n+d, n) == length:
                yield tuple(comb(n+i-1, i) for i in range(d+1))
    for k in range(2, (length-1)//2 + 1):
        s = length - 1 - 2*k
        if s < 2 or s > 2*k - 3:
            yield (1,) + (2,)*k + (1,)*s
    for prefix, minimum in [((1,2,3), 1), ((1,2,3,4), 2),
                            ((1,3,2), 0), ((1,3,6), 2)]:
        s = length - sum(prefix)
        if s >= minimum:
            yield prefix + (1,)*s
    if length == 10 or length >= 12:
        yield (1,2,3,2) + (1,)*(length-8)
    if length in (9,12,15):
        yield (1,2) + (3,)*(length//3-1)
    if length >= 8 and length%2 == 0 and length%6:
        yield (1,3) + (2,)*((length-4)//2)
    if length == 8:
        yield (1,3,4)
    if length == 16:
        yield (1,3,5,7)


def atlas_order(h):
    return (sum(h), h[1] if len(h)>1 else 0, len(h)-1, h[2:])
