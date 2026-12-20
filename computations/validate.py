"""Short union test and positive-row label. Inputs must already be admissible."""
from math import comb
from modality import decision


def direct(h):
    """Test the union of the lists in Theorem 14.1 on an admissible sequence."""
    h = tuple(h)
    e = len(h)-1
    if e <= 1 or h[2] == 1:
        return True
    n, a = h[1], h[2]
    if e == 2:
        u = min(a, (n+1)*n//2 - a)
        return u <= 1 or n == 3 or (n == 4 and u == 2)
    if all(h[i] == comb(n+i-1, n-1) for i in range(2, e+1)):
        return True
    if n >= 5:
        return False
    s = h[2:].count(1)
    k = e-s
    if n == 4:
        return h == (1,4,9,16) or (a == 2 and (k == 2 or s == 0))
    if n == 3:
        if a == 2:
            return (k,s) not in {(3,1),(4,2)} and not (3 <= s <= 2*k-7)
        if a in (3,6) and k == 2:
            return True
        return h in {(1,3,4,5), (1,3,5,7), (1,3,5,7,9), (1,3,6,9)}
    assert n == 2
    d = next(i for i in range(2, e+1) if h[i] < i+1)
    if d == 2:
        return True
    if h[d] == 1:
        return d <= 4 or (d == 5 and s >= 2)
    if d >= 4:
        return d == 4 and e <= 7 and h[4:] == (4,)*(e-3)
    if h[3] == 2:
        return not (3 <= s <= 2*k-8 or (k >= 4 and s == 2*k-6)
                    or (k,s) in {(5,1),(5,2),(5,3),(7,2)})
    assert h[3] == 3
    m, b = h[2:].count(3), h[2:].count(2)
    return (b == s == 0 or
            (s == 0 and m == 2 and b >= 2 and b != 3) or
            (s >= 2 and m+b <= 3 and (m,b,s) != (3,0,3)))


def letter(h):
    """Partition positive cases for the separate index check."""
    assert decision(h).dimension == '1'
    if h[1] == 2:
        if h[2] == 2:
            return 'A'
        return {2: 'B', 3: 'C', 4: 'D'}[h[3]]
    if h[2] == 2:
        return {3:'E', 4:'F'}[h[1]]
    return 'G'
