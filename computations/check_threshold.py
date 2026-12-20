"""Arithmetic checks on the threshold tables, independent of the original register."""
from collections import Counter
from modality import decision, successor
from crosscheck import admissible, atlas_order, capacity, finite_of_length
from finite_type import family as old_family
from validate import direct


def positive(length):
    """Disjoint positive rows indexed by length. No test of exclusion ranges."""
    n = length
    for t in range(2, n // 2 + 1):
        r = n - 3 - 2*t
        if 2 <= r < 2*t:
            yield (1,2) + (2,)*t + (1,)*r
    if n in (8, 9, 11):
        yield (1,2,3,2) + (1,)*(n-8)
    for k in range(4, n // 2 + 1):
        s = n - 2*k - 2
        if (s >= 2*k-5 or (s == 2*k-7 and k >= 6) or s == 0
                or (s == 1 and k != 5) or (s == 2 and k >= 6 and k != 7)):
            yield (1,2,3) + (2,)*(k-2) + (1,)*s
    if n >= 18 and n % 3 == 0:
        yield (1,2) + (3,)*((n-3)//3)
    if n >= 11:
        yield (1,2,3,3) + (1,)*(n-9)
    if n >= 14 and n != 15:
        yield (1,2,3,3,3) + (1,)*(n-12)
    if n >= 13:
        yield (1,2,3,3,2) + (1,)*(n-11)
        if n % 2 and n != 15:
            yield (1,2,3,3) + (2,)*((n-9)//2)
    if n == 11:
        yield (1,2,3,4,1)
    if n >= 17:
        yield (1,2,3,4,5) + (1,)*(n-15)
    if n in (14, 18, 22, 26):
        yield (1,2,3,4) + (4,)*((n-10)//4)

    if n >= 12 and n % 6 == 0:
        yield (1,3) + (2,)*((n-4)//2)
    if n >= 10:
        yield (1,3,2,2) + (1,)*(n-8)
    if n == 11 or n >= 13:
        yield (1,3,2,2,2) + (1,)*(n-10)
    for k in range(5, n // 2 + 1):
        s = n-2*k-2
        if s in (1, 2) or s >= 2*k-6:
            yield (1,3) + (2,)*(k-1) + (1,)*s
    if n >= 7:
        yield (1,3,3) + (1,)*(n-7)
        yield (1,4,2) + (1,)*(n-7)
    if n >= 9 and n % 2:
        yield (1,4) + (2,)*((n-5)//2)
    for special in [(1,3,4,5), (1,3,5,7,9), (1,3,6,1), (1,3,6,9),
                    (1,4,8), (1,4,9,16)]:
        if n == sum(special):
            yield special


def times(a, b):
    """Integer coefficient vectors, low powers first."""
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def numerator():
    """Form (1-q)(1-q^12) times the seven generating function rows."""
    p = Counter()
    def term(start, step=0, extra_one=False, sign=1):
        # Possible denominators 1, 1-q^step, (1-q)(1-q^step).
        assert (step in (1,2,3,4,6) or step == 0 and not extra_one)
        residual = ([int(i % step == 0) for i in range(12)]
                    if step else [1]+[0]*11+[-1])
        if not extra_one:
            residual = times(residual, [1,-1])
        for j,v in enumerate(residual):
            p[j+start] += sign*v
    term(9,4,True)

    for j in (8,9,11): term(j)
    for j in (10,11,12): term(j,2)
    for j in (12,13,14,18): term(j,sign=-1)
    term(19,4)
    term(13,4,True)

    term(18,3)
    for j in (11,14,13): term(j,1)
    term(13,2)
    term(15,sign=-2)

    for j in (11,14,18,22,26): term(j)
    term(17,1)

    term(12,6)
    term(10,1)
    term(11)
    term(13,1,sign=2)
    term(16,4,True)

    term(7,1)
    for j in (13,25,11,19): term(j)
    term(7,1)
    term(9,2)
    for j in (13,30): term(j)
    return {j:p[j] for j in sorted(p) if p[j]}


def check_series(last):
    num = numerator()
    print("numerator of (1-t)(1-t^12) series", num)
    print("degree", max(num), "value at 1", sum(num.values()))
    assert max(num) == 43 and sum(num.values()) == 9
    counts = Counter()
    for n in range(1,last+1):
        rows = list(positive(n))
        assert len(set(rows)) == len(rows), n
        assert all(sum(h)==n and decision(h).dimension=="1" for h in rows), n
        counts[n] = len(rows)
        assert counts[n]-counts[n-1]-counts[n-12]+counts[n-13] == num.get(n,0), n
        if n >= 43:
            assert counts[n] == counts[n-12]+9, n
    print("lengths 1..30", [counts[n] for n in range(1,31)])
    print("periodic offsets from 31", [4*counts[n]-3*n for n in range(36,48)])
    print("positive rows through", last, sum(counts.values()))
    return counts


def small_table(ordered):
    assert len(ordered) == len(set(ordered)) == 762
    tally = Counter(decision(h).dimension for h in ordered)
    assert tally == {"0":178, "1":72, "2":3, ">=2":509}
    print("lengths 1..15 by predicted threshold", tally)


def controls():
    for d in range(1,33):
        for v in range(1,65):
            assert successor(v,d) == capacity(d,v), (d,v)
    for h in [(),(2,),(1,0),(1,2,-1),(1,True),(1,3,1.5),(1,1,2),(1,2,2,3),
              (1,3,5,8),(1,3,3,3,2,3),(1,3,6,9,13),(1,2,3,4,4,5)]:
        try:
            decision(h)
        except ValueError:
            continue
        raise AssertionError(h)
    edge = {}
    for k in range(3,121):
        for s in {0,1,2,3,4,5,k-2,2*k-8,2*k-7,2*k-6,2*k-5,2*k-4,2*k-3,2*k-2}:
            if s < 0:
                continue
            for head in [(1,2)+(2,)*(k-1), (1,2,3)+(2,)*(k-2), (1,3)+(2,)*(k-1),
                         (1,4)+(2,)*(k-1)]:
                h = head+(1,)*s
                result = decision(h)
                assert (result.dimension == "0") == (old_family(h) is not None), h
                edge.setdefault(sum(h), {})[h] = result.dimension
    for length, rows in edge.items():
        yes = set(positive(length))
        for h,d in rows.items():
            assert (d == "1") == (h in yes), h
    print("distinct edge tests",sum(map(len,edge.values())))
    print("growth, invalid inputs, and transition tests passed")


def check(limit=43):
    if not __debug__:
        raise RuntimeError("The checks require assertions. Use python3 -B, without -O.")
    counts = check_series(120)
    controls()
    small = []
    expected0 = {h for size in range(1,limit+1) for h in finite_of_length(size)}
    expected1 = {h for size in range(1,limit+1) for h in positive(size)}
    assert expected0.isdisjoint(expected1)
    table = Counter()
    for h in admissible((1,),limit-1):
        n = sum(h)
        result = decision(h)
        assert result.at_most_one == direct(h), h
        table[n,result.dimension] += 1
        assert (result.dimension == "0") == (old_family(h) is not None) == (h in expected0), h
        assert (result.dimension == "1") == (h in expected1), h
        if result.dimension == "0":
            expected0.remove(h)
        if result.dimension == "1":
            expected1.remove(h)
        if n <= 15:
            small.append(h)
    assert not expected0 and not expected1
    print("length admissible zero one two_or_more (incl proven_exactly_two)")
    for n in range(1,limit+1):
        a,b,c,d = (table[n,k] for k in ("0","1","2",">=2"))
        assert b == counts[n]
        print(n,a+b+c+d,a,b,c+d,c)
    print("cumulative through",limit, sum(table.values()),
          {k:sum(table[n,k] for n in range(1,limit+1)) for k in ("0","1","2",">=2")})
    small_table(sorted(small,key=atlas_order))
    print("All arithmetic and classification-table checks passed.")


if __name__ == "__main__":
    check()
