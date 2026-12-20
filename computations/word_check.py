"""Sparse fraction-free verification of Witness.txt over Q(u,v).

No computer algebra packages. The coefficient arithmetic uses literal integer
polynomials in the two parameters. Generator substitutions are indexed only by
positive nonpivot words. The ideal is included in every component of the
comparison vector space instead of using a quotient projection.
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
import re
import sys

# Encode monomials of x,y,z,w,u,v as sums of powers of 32. All exponents
# occurring in an INPUT polynomial, derivative or truncated product are <32.
# For PARAMETER elimination, use unbounded pairs of integers separately.
x, y, z, w, u, v = (32**i for i in range(6))
letters = (x,y,z,w)


def exp(monomial, letter):
    return monomial // letter % 32


def add(row, i, monomial, value):
    if not value:
        return
    p = row.setdefault(i,{})
    p[monomial] = p.get(monomial,0)+value
    if not p[monomial]:
        del p[monomial]
        if not p:
            del row[i]


def accumulate(target, row, factor, sign):
    for slot, poly in row.items():
        for (i,j), a in poly.items():
            for (k,l), b in factor.items():
                add(target, slot, (i+k,j+l), sign*a*b)


def primitive(row):
    # Remove a common integer and parameter monomial. Rank is over Q(u,v).
    if not row:
        return row
    i0 = min(i for p in row.values() for i,j in p)
    j0 = min(j for p in row.values() for i,j in p)
    g = gcd(*(a for p in row.values() for a in p.values()))
    if g == 1 and i0 == j0 == 0:
        return row
    return {slot: {(i-i0,j-j0):a//g for (i,j),a in poly.items()}
            for slot,poly in row.items()}


def insert(pivots, row):
    while row:
        first = min(row)
        if first not in pivots:
            pivots[first] = primitive(row)
            return
        same = pivots[first]
        lower = {}
        accumulate(lower,row,same[first],1)
        accumulate(lower,same,row[first],-1)
        assert first not in lower
        row = primitive(lower)


def make_rows(raw):
    # A signed word has unit coefficient. Repeated terms count with multiplicity.
    for row in raw:
        yield [(abs(a) % u, (exp(abs(a),u),exp(abs(a),v)), 1 if a>0 else -1) for a in row]


def calculate(n, e, original):
    variables = letters[:n]
    rows = list(make_rows(original))
    degrees = {sum(c):j for j in range(e+1) for c in combinations_with_replacement(variables,j)}
    index = {word:i for i,word in enumerate(degrees)}
    size = len(index)
    pivots = {}
    for f in rows:
        for t in index:
            a = {}
            for monomial, powers, sign in f:
                pos = index.get(t+monomial)
                if pos is not None:
                    add(a,pos,powers,sign)
            insert(pivots,a)
    basis = [m for m,i in index.items() if i not in pivots]
    counts = Counter(degrees[m] for m in basis)
    h = [counts[j] for j in range(e+1)]
    assert h[0] == 1 and h[1] == n
    # One independent copy of the whole relation subspace per equation.
    span = {j*size+lead:{j*size+i:p for i,p in a.items()}
            for j in range(len(rows)) for lead,a in pivots.items()}
    base = len(span)
    for letter in variables:
        for t in basis[1:]:
            a = {}
            for j,f in enumerate(rows):
                for monomial,powers,sign in f:
                    coef = sign*exp(monomial,letter)
                    pos = index.get(monomial-letter+t)
                    if coef and pos is not None:
                        add(a,j*size+pos,powers,coef)
            insert(span,a)
    left = len(span)-base
    for di,dj in ((1,0),(0,1)):
        a = {}
        for j,f in enumerate(rows):
            for monomial,(i,k),sign in f:
                coef = sign*(i if di else k)
                if coef and monomial in index:
                    add(a,j*size+index[monomial],(i-di,k-dj),coef)
        insert(span,a)
    return h,left,len(span)-base


def sample_cases():
    # Independent monomial expansions. Indices after the label give n,e.
    for e in (6,7,8):
        yield "B5-"+str(e),2,e,[
            [4*y, -2*x-3*y, -u-2*x-3*y, -v-2*x-3*y,
             u+4*x+2*y,v+4*x+2*y,u+v+4*x+2*y,-u-v-6*x-y]]
    yield "I5 interior",2,11,[[7*x+y],[x+2*y,-4*x-y,-u-7*x,-8*x],
                              [3*y,-3*x-2*y,-u-6*x-y,-7*x-y,-v-11*x]]
    yield "T71",3,9,[[5*x+y],[x+2*y,-3*x-y,-8*x],
                     [3*y,-2*x-2*y,-7*x-y,-u-4*x-y,-v-9*x],
                     [x+z],[y+z],[2*z,-4*x-y]]
    yield "H45",4,3,[[2*w,-v-3*x,-v-3*y,-v-3*z,u+v+x+y+z]]
    for label,e,t in [("B1 finite",7,5),("B1 resonance",5,4)]:
        yield label,2,e,[[3*x+y],[2*y,-u-2*x-y,-v-t*x]]
    yield "T23",3,4,[[2*z,-v-3*x-y,v+2*x+2*y,u+v+2*x+2*y,-u-v-x-3*y]]
    yield "T44",3,3,[[x+z,-u-v-2*x-y],[y+z,v+3*x,v+3*y]]
    yield "T61",3,6,[[x+y],[y+z,-v-6*x],[2*y,-2*z,-u-6*x],[2*x+z],[x+2*z],[3*z]]
    yield "T70",3,3,[[x+z],[y+z],[2*z,-2*x-y,-v-x-2*y],[3*x,u+x+2*y],[3*y,2*x+y]]
    yield "T73a",3,4,[[3*x+y],[x+z],[y+z,-2*x-y,-u-4*x],[2*y,2*z,-v-4*x],[x+2*y],[3*y]]
    yield "T72",3,5,[[3*x+y],[2*x+z],[2*y,-4*x,-u-2*x-y],[y+z,-v-2*x-y],[2*z,-4*x,-2*x-y]]
    yield "P4",3,4,[[2*x+z],[2*y,-4*x],[y+z,-4*x],[2*z,-u-2*x-y,-v-4*x]]
    yield "T74",3,5,[[4*x+y],[2*x+z],[2*y,-4*x],[y+z,-u-2*x-y],[2*z,-4*x,-v-2*x-y]]
    yield "T73b",3,6,[[4*x+y],[2*x+z],[2*y,-2*x-y],[y+z,-5*x,-u-3*x-y],[2*z,-v-6*x]]
    for k in (5,6,7):
        yield "P"+str(k),3,k,[[2*x+z],[2*y,-x-z,-4*x],[y+z,-(k-2)*x-y,-u-k*x],[2*z,-v-(k-1)*x-y]]
    for k,s in ((3,1),(4,1),(4,2)):
        end=(k+s)*x
        last=(k-1)*x+y
        yield f"N5a-({k},{s})",3,k+s,[[k*x+y],[x+z],[2*y,-u-last,-v-end],[y+z,-end],[2*z,-last]]
    yield "N5a nonzero m",3,5,[[4*x+y],[x+z],[2*y,-u-3*x-y,-v-5*x],[y+z,-5*x],[2*z,-3*x-y,-5*x]]
    yield "N5b",3,8,[[5*x+y],[x+z],[2*y,-3*x-y,-u-6*x,-7*x],[y+z,-v-8*x],[2*z,-4*x-y]]
    for k,s in ((5,1),(7,2)):
        yield f"I5a-({k},{s})",2,k+s,[[k*x+y],[x+2*y,-k*x],
            [3*y,-(k-1)*x-y,-u-(k-1)*x-y,-v-(k+s)*x]]
    for k,s,r in ((4,2,2),(5,4,3),(6,3,3)):
        yield f"I5b-({k},{s})",2,k+s,[[k*x+y],[x+2*y,-(r+1)*x-y,-u-(2*r+1)*x],
            [3*y,-r*x-2*y,-u-(2*r)*x-y,-v-(k+s)*x]]
    for s in (2,3):
        yield "I5c-"+str(s),2,5+s,[[5*x+y],[x+2*y,-3*x-y,-u-5*x],
            [3*y,-2*x-2*y,-u-4*x-y,-v-4*x-y]]
    yield "II2-3,3",2,7,[[4*x+y],[3*x+2*y,-u-7*x],[3*y,-2*x-2*y,-v-6*x]]
    yield "II2-4,2",2,7,[[5*x+y],[4*x+2*y],[3*y,-2*x-2*y,-u-4*x-y,-v-6*x]]
    yield "II4A",2,7,[[5*x+y],[2*x+2*y,-4*x-y,-u-6*x],
                      [3*y,-2*x-2*y,-u-4*x-y,-4*x-y,-v-6*x]]
    for label,k,e in [("II4B",7,7),("II4D",5,8)]:
        yield label,2,e,[[k*x+y],[3*x+2*y,-7*x],
                         [3*y,-4*x-y,-2*x-2*y,6*x,-u-4*x-y,-v-6*x]]
    for label,k,e in [("II4C",5,6),("II5-3,0",6,6)]:
        yield label,2,e,[[k*x+y],[2*x+2*y,-6*x],[3*y,-4*x-y,-u-4*x-y,-v-6*x]]
    yield "II4E",2,6,[[6*x+y],[3*x+2*y],[3*y,-2*x-2*y,-u-4*x-y,-v-6*x]]


def check(subset=False):
    assert __debug__
    answers = {}
    for row in Path(__file__).with_name("Witness.txt").read_text().splitlines():
        if row.startswith("("):
            name,hilbert,_,_,rk,aug,jump = re.fullmatch(
                r"\((.*?), \{([\d, ]+)\}, (\d+), (\d+), (\d+), (\d+), (\d+)\)",row).groups()
            assert name not in answers and int(jump)==int(aug)-int(rk)
            answers[name] = list(map(int,hilbert.split(", "))),int(rk),int(aug)
    assert len(answers)==40
    jumps = Counter()
    for i,(name,n,e,rows) in enumerate(sample_cases()):
        if subset and i>=6:
            break
        got = calculate(n,e,rows)
        assert got == answers.pop(name), (name, got, "unexpected record")
        jumps[got[2]-got[1]] += 1
    if not subset:
        assert not answers
    print("Exact word and parameter rank comparisons by jump", dict(sorted(jumps.items())))

if __name__=="__main__":
    if not __debug__:
        sys.exit("Rerun without -O")
    check()
