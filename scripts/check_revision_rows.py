"""Independent finite diagnostics for the mathematical paper. Python >= 3.10.

All coefficients are rational. The checker forms the ideal of the displayed
relations in a truncated polynomial ring and differentiates the relations
themselves. It uses no formulas for velocities from the paper and no classifier.
Each rank concerns the specified sample only. It cannot certify a uniform
upper bound or establish generic orbit dimension from a single rank.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Run Python without -O so that all assertions are checked.")


# A coefficient of epsilon for each parameter. Products of two vanish.
# Monomials are exponent tuples. The last key entry is the parameter label.
class Poly(dict):
    @staticmethod
    def coerce(x):
        return x if isinstance(x, Poly) else Poly({(zero, -1): x} if x else {})

    def __add__(self, other):
        return Poly(add(dict(self), Poly.coerce(other)))
    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -a for k, a in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        out = {}
        for (x, i), a in self.items():
            for (y, j), b in Poly.coerce(other).items():
                if i >= 0 and j >= 0:
                    continue
                k = plus(x, y), max(i, j)
                out[k] = out.get(k, 0) + a*b
        return Poly({k: a for k, a in out.items() if a})

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        if n == 0:
            return Poly.coerce(1)
        if n == 1:
            return self
        p = self ** (n // 2)
        return p*p if n % 2 == 0 else p*p*self

    def part(self, i):
        return {x: a for (x, j), a in self.items() if j == i and a}


@lru_cache(maxsize=8192)
def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def add(u, v, c=1):
    for k, a in v.items():
        x = u.get(k, 0) + c*a
        if x:
            u[k] = x
        else:
            u.pop(k, None)
    return u


def derivative(f, i):
    return {u[:i] + (u[i]-1,) + u[i+1:]: u[i]*c for u, c in f.items() if u[i]}


@lru_cache(None)
def monomials(n, d):
    if n == 1:
        return ((d,),)
    return tuple((i,) + v for i in range(d+1) for v in monomials(n-1, d-i))


def mul_word(f, w, e):
    return {plus(m, w): a for m, a in f.items() if sum(m)+sum(w) <= e}


def reduce(v, basis):
    # The input is consumed. Least degree first gives the filtered quotient.
    result = {}
    while v:
        k = min(v)
        if k in basis:
            add(v, basis[k], -v[k])
        else:
            result[k] = v.pop(k)
    return result


def insert(v, basis):
    w = reduce(v, basis)
    if w:
        k = min(w)
        basis[k] = {j: Q(a, w[k]) for j, a in w.items()}


def quotient(rel, H):
    e = len(H)-1
    n = H[1]
    # The index orders monomials by increasing total degree. Each pivot
    # eliminates the earliest surviving term, preserving the filtration.
    words = [m for d in range(e+1) for m in monomials(n, d)]
    idx = {m: i for i, m in enumerate(words)}
    basis = {}
    for f in rel:
        if not f:
            continue
        d = min(map(sum, f))
        for a in range(e-d+1):
            for w in monomials(n, a):
                insert({idx[m]: b for m, b in mul_word(f, w, e).items()}, basis)
    free = [m for m in words if idx[m] not in basis]
    h = Counter(map(sum, free))
    actual = tuple(h[j] for j in range(e+1))
    assert actual == tuple(H), (actual, H)
    def normal(f):
        return reduce({idx[m]: b for m, b in f.items() if sum(m) <= e}, basis)
    return free[1:], normal


def jump(H, function, values, active):
    """Rank gained by the listed parameter directions over all substitutions.

    The quotient radical has basis free. For generator i and w in free,
    the corresponding orbit vector evaluates w times the i-th partial
    of every relation. No assumption on generic rank is made here.
    """
    global zero
    e, n = len(H)-1, H[1]
    zero = (0,)*n
    variables = [Poly({(zero[:i]+(1,)+zero[i+1:], -1): 1}) for i in range(n)]
    p = [Poly.coerce(v) + (Poly({(zero, i): 1}) if i in active else 0)
         for i, v in enumerate(values)]
    full = list(function(*variables, *p))
    rel = [f.part(-1) for f in full]
    free, normal = quotient(rel, H)
    def column(fs):
        return {(j, k): a for j, f in enumerate(fs) for k, a in normal(f).items()}
    span = {}
    for i in range(n):
        diff = [derivative(f, i) for f in rel]
        for w in free:
            insert(column(mul_word(f, w, e) for f in diff), span)
    before = len(span)
    for i in active:
        insert(column(f.part(i) for f in full), span)
    return len(span)-before


stats = Counter()
bad = []
values = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)

def check(label, H, fun, count, lo, hi=None, point=None, active=None):
    point = values[:count] if point is None else point
    assert len(point) == count
    if active is None:
        active = range(count)
    result = jump(H, fun, point, active)
    stats[label, result] += 1
    if result < lo or (hi is not None and hi < result):
        bad.append((label,H,point,list(active),result,lo,hi))
        if len(bad) < 6:
            print("Inspect", bad[-1], flush=True)


def hb(k, s):
    return [1,2,3]+[2]*(k-2)+[1]*s


def hc(m, b, s):
    return [1,2]+[3]*m+[2]*b+[1]*s


def test_b():
    for k in range(4, 13):
        for s in range(2*k+3):
            e = k+s
            H = hb(k, s)
            def model(spec):
                def rows(x, y, *p):
                    c, d, A, B = spec(x, *p)
                    w = y*y-c*y-d
                    return [x**k*y, x*w, y*w-A*x**(k-1)*y-B*x**e]
                return rows
            if s <= k-2:
                f = lambda x,h: (0, x**(k-1), h-1, 0)
            else:
                f = lambda x,h: (x**(k-2), x**(e-2), 0, h-(k == 4))
            check("B witnesses", H, model(f), 1, 1)
            if k == 2*s+3:
                check("B lower 1", H, model(lambda x,a,b: (0,x**(k-1),a,b)), 2, 2)
            if s == 2*k-6:
                check("B lower 2", H, model(lambda x,v,b: (x**(k-2),v*x**(2*k-4),0,b)), 2, 2)
            if k == 5 and s in (2,3):
                check("B lower 3", H, model(lambda x,v,a: (x**2,v*x**4,a,0)), 2, 2)
            if s == 3 and k >= 6:
                check("B lower 4", H, model(lambda x,v,b,a: (x**3,v*x**6,a,b)), 3, 2,
                      point=(2,3,5 if k>=7 else 0), active=range(3 if k>=7 else 2))
            if 4 <= s <= 2*k-8:
                r = (s+3)//2
                check("B lower 5", H, model(lambda x,v,w,b: (x**r,x**(2*r)*(v+w*x),0,b)), 3, 2)
            if k >= 6 and s == 2*k-7:
                r = k-3
                check("B upper b", H, model(lambda x,v,w,a,b: (x**r,x**(2*r)*(v+w*x),a,b)), 4, 0, 1)
            if k >= 6 and s == 2 and k != 7:
                check("B upper c", H, model(lambda x,v,a,b: (x**2,v*x**4,a,b)), 3, 0, 1)


def test_c0():
    for m in range(2,9):
        for s in range(2,12):
            H = hc(m,0,s)
            e = m+s+1
            def model(spec):
                def rows(x,y,*v):
                    h,P,Q0,d = spec(x,*v)
                    return [x**(m+1)*y, x**m*y**2-d*x**e, y**3-h*y**2-P*y-Q0]
                return rows
            if m >= 4:
                if s == 2:
                    check("C0 lower short", H, model(lambda x,v,w: (x**2,v*x**4,w*x**6,0)), 2, 2)
                else:
                    check("C0 lower long", H, model(lambda x,v,w,d: (x**2,v*x**4,w*x**(s+3),d)), 3, 3 if s==3 else 2)
            elif (m,s) == (3,3):
                check("C0 special", H, model(lambda x,t,r,d: (t*x**2,0,r*x**6,d)), 3, 2)
            else:
                for a,p in ((1,0),(2,-1),(0,0)):
                    f = lambda x,d,q,r,z,u,t: (a*x+t*x**2,p*x**2+u*x**3,x**(s+2)*(q+r*x+z*x**2),d)
                    n = 3 if m == 2 else 5 if a else 6
                    check("C0 upper", H, model(f), 6, 0, 1, point=values[:n]+(0,)*(6-n),active=range(n))


def test_c():
    for m in range(2,7):
        for b in range(1,9):
            for s in range(9):
                k = m+1+b
                H = hc(m,b,s)
                def model(spec):
                    def rows(x,y,*p):
                        c,d,h,P,Q0 = spec(x,*p)
                        w = y**2-c*y-d
                        return [x**k*y,x**m*w,y*w-h*w-P*y-Q0]
                    return rows
                if min(b,s) >= 2:
                    check("C lower A", H, model(lambda x,C,v,p,q: (C*x**2,v*x**(s+2),0,p*x**(b+2),q*x**(b+s+2))), 4, 2)
                if min(m,b) >= 3 and s <= 1:
                    check("C lower B", H, model(lambda x,v,t,p,q: (0,v*x**4,t*x**2,p*x**(b+1),q*x**(b+3))), 4, 2)
                if (b,s) == (2,1) or ((b,s) == (1,2) and m >= 3):
                    n = 3 if m==2 else 4
                    check("C lower C", H, model(lambda x,v,p,q,t: (0,v*x**4,t*x**2,p*x**4,q*x**6)), 4, 2,
                          point=values[:n]+(0,)*(4-n), active=range(n))
                if m >= 3 and b == 1 and s >= 3:
                    check("C lower D", H, model(lambda x,v,t,p,q: (0,v*x**(s+1),t*x**2,p*x**4,q*x**(s+3))), 4, 2)
                if m >= 3 and (b,s) == (2,0):
                    check("C lower E", H, model(lambda x,t,p,q: (0,0,t*x**2,p*x**4,q*x**6)), 3, 2)
                if m == 2 and s == 1 and b >= 3:
                    n = 5 if b == 3 else 4
                    check("C single one", H, model(lambda x,v,p,u,r,q: (0,v*x**(b+1),0,x**(b+1)*(p+u*x),x**(b+3)*(q+r*x))), 5, 2,
                          point=values[:n]+(0,)*(5-n), active=range(n))
                if (m,b,s) == (2,3,0):
                    check("C special", H, model(lambda x,v,p,r: (0,v*x**4,0,p*x**4,r*x**6)), 3, 2)
                if m == 2 and b >= 2 and b != 3 and s == 0:
                    N = b+1
                    for n in range(3,N+1):
                        check("C no tail upper", H, model(lambda x,v,p,u,q,r: (0,v*x**n,0,x**N*(p+u*x),x**(N+1)*(q+r*x))), 5, 0, 1)


def test_c1():
    for s in range(2,11):
        H = hc(2,1,s)
        for A,B,levels in ((1,0,(0,1,2)),(2,-1,(1,Q(2,3),2)),(0,0,(0,1))):
            for l in levels:
                def rows(x,y,d,g,u,q,r):
                    return [x**4*y,x*x*y*y-l*x**3*y-d*x**(s+3)-g*x**(s+4),
                            y**3-A*x*y*y-B*x*x*y-u*x**3*y-(l-A)*d*x**(s+2)-q*x**(s+3)-r*x**(s+4)]
                for bits in product((0,1),repeat=5):
                    v = [values[i]*bits[i] for i in range(5)]
                    check("C1 supports", H, rows, 5, 0, 1, point=v,active=[i for i,t in enumerate(bits) if t])
                if s==3 and A==l==0:
                    check("C1 discriminant", H, lambda x,y,t,g,r: rows(x,y,-t*t,g,0,2*t**3,r), 3, 0, 1)

def test_ternary():
    for e in range(3,12):
        def single(x,y,z,l):
            return [y*z-x**e,y*y-z*z-l*x**e,x*y,x*x*z,x*z*z,y**3,z**3]
        check("Ternary 1 sign", [1,3,3]+[1]*(e-2), single, 1, 1)
    for k in range(3,9):
        H = [1,3,3]+[2]*(k-2)
        if k >= 5:
            def plateau(x,y,z,d,v,a,l):
                return [x**k*y,x*x*z,y*y-x*z-d*x**4,y*z-v*x**(k-2)*y-a*x**k,z*z-l*x**(k-1)*y]
            check("Ternary plateau", H, plateau, 4, 3 if k==5 else 2)
        elif k==4:
            def plateau4(x,y,z,d,a,l,m):
                return [x**4*y,x*x*z,y*y-d*x**4,y*z-a*x**4,z*z-l*x**2*y-m*x**4]
            check("Ternary plateau 4", H, plateau4, 4, 2)
        for s in range(1,10):
            e = k+s
            if k >= 5:
                def positive(x,y,z,a,b,l,d):
                    R,T = x**(k-1)*y,x**e
                    w = y*y-(x**(k-1) if s==1 else x*x*y+d*x**(s+3))
                    return [x**k*y,x*w,y*w-a*R-b*T,x*z,y*z,z*z-R-l*T]
                check("Ternary positive", H+[1]*s, positive, 4, 3 if (k,s)==(5,1) else 2, active=range(3 if s==1 else 4))
            if s >= k-1:
                def longtail(x,y,z,a,b,c):
                    R,E = x**(k-1)*y,x**(e-1)
                    return [x**k*y,x*x*z,y*y-E-a*R,y*z-b*R,z*z-E-c*R]
                check("Ternary long", H+[1]*s, longtail, 3, 3 if s==k-1 else 2)
    def short31(x,y,z,a,b,c,d):
        R,T = x*x*y,x**4
        return [x**3*y,x*z,y*z-a*R-b*T,y*y+z*z-c*R-d*T,x*y*y,y**3,z**3,y*y*z,y*z*z]
    def short42(x,y,z,a,b):
        return [x**4*y,x*x*z,y*y-x*x*y,y*z-x**5-a*x**3*y,z*z-b*x**6]
    def short41(x,y,z,a,b,c,d,f,g):
        L,E = x*x*y,x**4
        return [x**4*y,x*x*z,y*y-a*L-d*E,y*z-b*L-f*E,z*z-c*L-g*E]
    check("Ternary short 31", [1,3,3,2,1],short31,4,2)
    check("Ternary short 42", [1,3,3,2,2,1,1],short42,2,2)
    check("Ternary short 41", [1,3,3,2,2,1],short41,6,2)


def test_narrow():
    for k in range(3,10):
        for s in range(0,11):
            H = [1,3]+[2]*(k-1)+[1]*s
            e = k+s
            def family(spec):
                def rows(x,y,z,*v):
                    return [x**k*y,x*z]+spec(x,y,z,x**(k-1)*y,x**e,*v)
                return rows
            if s==0:
                if k%3 == 2:
                    f = lambda x,y,z,R,X,l: [y*y-x**(2*((k+1)//3)),y*z-X,z*z-l*R]
                    check("E resonance", H, family(f), 1, 1)
                continue
            def signs(x,y,z,R,X,l):
                if s >= k-1:
                    return [y*y-R-X,y*z-l*X,z*z-R]
                p = 5 if s==1 and k>=4 else s+3
                return [y*y-x**p,y*z-l*X,z*z-R-X]
            check("E tails", H, family(signs), 1, 1)
            def pair(x,y,z,R,X,a,b,c,d,f,g):
                return [y*y-a*R-d*X,y*z-b*R-f*X,z*z-c*R-g*X]
            check("E pairs", H, family(pair), 6, 2 if s==k-2 else 1)
            if 3 <= s <= 2*k-7:
                r = min(k-1,s+1)-1
                f = lambda x,y,z,R,X,l,d: [y*y-x**r*y-x**(2*r)*(l+x),y*z-d*X,z*z-R]
                check("E interval", H, family(f), 2, 2)


def test_higher():
    # Differentiate the entire indicated cubic kernel on W, before varying
    # the quartic quotient. Use a sorted-word order independent of the paper.
    def lex(n,d):
        return sorted(monomials(n,d),key=lambda w:w[::-1])

    expected = {5:(6,1,2),6:(7,2,3),7:(9,3,6),8:(10,4,5),9:(12,3,2)}
    # The non-lex c=5 estimates in Section 12, including both endpoints.
    small = {(b, r): (10-b)*(b+1-r) + r - 7 - max(0, 3-r)
             for b in range(4, 9) for r in range(5)}
    assert min(small.values()) == 3 and small[4, 4] == 3 and small[8, 4] == 7
    count = len(small)
    for b in range(5,10):
        missing = lex(3,3)[b:]
        W = [w for w in missing if w[2]>=2]
        units = lex(3,1)
        allowed = set(lex(3,4)) - {plus(m,u) for m in missing for u in units}
        M = len(allowed)
        rank = {}
        for i,shift in product(range(3),lex(3,2)):
            col = {}
            for m in W:
                for term,coef in derivative({m:1},i).items():
                    dest = plus(term,shift)
                    if dest in allowed:
                        col[m,dest] = coef
            insert(col,rank)
        D = len(rank)
        bounds = [(c-r)*(M-c+len(W))+r-7-D for c in range(6,M+1) for r in range(5)]
        count += len(bounds)
        assert (M,D,min(bounds)) == expected[b]
        if b==9:
            assert min((5-r)*(M-5+len(W))+r-7-D for r in range(5)) == 2
            count += 5
        print("Higher cubic b, M, D', minimum",b,M,D,min(bounds))
    assert count == 125
    print("Checked",count,"numerical bounds, including b=9, c=5.")

def test_selector():
    """Section 3. A linear symmetry preserving kernels can move the marking."""
    points = list(product((-1, 1), repeat=4))
    # x_0=1. The normal forms of the cubics are all squarefree monomials
    # in the remaining four variables, except for the product of all four.
    indices = [m for m in product((0, 1), repeat=4) if sum(m) <= 3]
    rows = [{j: prod(x**d for x, d in zip(p, m)) for j, m in enumerate(indices)}
            for p in points]
    for j in range(15):
        assert sum(prod(p)*row[j] for p, row in zip(points, rows)) == 0
    for omit in range(16):
        basis = {}
        for i, row in enumerate(rows):
            if i != omit:
                insert(dict(row), basis)
        assert len(basis) == 15
    # Take the selector for (-1,-1,-1,-1), omitting (1,1,1,1).
    # Its value at the omitted point is forced by the relation above.
    w = {points[0]: 1, points[-1]: -1}
    changed = [w.get((-p[0], *p[1:]), 0) for p in points[:-1]]
    assert sum(bool(t) for t in changed) == 2
    print("All 16 markings have rank 15. A flipped selector has support 2.")


if __name__ == "__main__":
    test_selector()
    test_higher()
    for run in (test_b, test_c0, test_c, test_c1, test_ternary, test_narrow):
        run()
        print(run.__name__,"done",flush=True)
    print("Family | rank jump | samples")
    for (name, rank), count in sorted(stats.items()):
        print(name, rank, count, sep=" | ")
    print("Checked",sum(stats.values()),"samples.",len(bad),"to inspect.")
    assert sum(stats.values()) == 3283
    assert not bad
