-- Two-parameter infinitesimal checks over QQ(U,V).
-- M2 --no-threads -q --silent --no-prompts --stop --no-debug \
--   -e 'pilotOnly=false; load "witnesses.m2"; exit 0'
-- Source rings include symbols u,v. Only active tangent variables are truncated.
-- Compare the two derivative columns with ALL positive generator substitutions.
-- Adapted from the checks for Hilbert functions of finite type (2026).
AQ = QQ[u,v,x,y,z,w];
KQ = frac QQ[U,V];
readQ = map(KQ,AQ,{promote(U,KQ),promote(V,KQ),0,0,0,0});
testQ = (label,h,rels,expected) -> (
    cutoff := #h;
    varsQ := take({x,y,z,w},h#1);
    radQ := ideal varsQ;
    byDegree := apply(cutoff,d -> flatten entries gens(radQ^d));
    words := flatten byDegree;
    positive := drop(words,1);
    n := #words;
    assert(first words == 1 and n == binomial(cutoff-1+h#1,h#1));
    coeffQ := fs -> (
        pol := matrix {fs};
        (mon,cf) := coefficients(pol,Variables=>varsQ,Monomials=>words);
        assert(mon == matrix{words});
        assert((pol-mon*cf) % (radQ^cutoff) == 0);
        map(KQ^n,KQ^(#fs),entries readQ(cf))
        );
    -- All relations here start at degree >=2. Higher multiples vanish.
    mult := flatten take(byDegree,cutoff-2);
    assert(all(rels,f -> f % (radQ^2) == 0));
    relmat := coeffQ flatten apply(rels,f -> apply(mult,t -> t*f));
    lens := prepend(0,apply(toList(1..cutoff),j -> (
        nj := binomial(j-1+h#1,h#1);
        nj-rank (relmat^{0..nj-1})
        )));
    observed := apply(cutoff,i -> lens#(i+1)-lens#i);
    if not (observed === h) then print(label,h,observed);
    assert(observed === h);
    proj := transpose gens ker transpose relmat;
    assert(proj*relmat == 0 and rank proj + rank relmat == n);
    blocks := apply(rels,f -> (
        jac := flatten apply(varsQ,a -> apply(positive,t -> t*diff(a,f)));
        proj * coeffQ join(jac,{diff(u,f),diff(v,f)})
        ));
    aug := fold((a,b) -> a || b,blocks);
    lhs := aug_{0..numcols aug-3};
    rk := rank lhs;
    ark := rank aug;
    print(label,observed,n,numcols relmat,rk,ark,ark-rk);
    assert(ark == rk + expected);
    );
blockQ = (k,s) -> join({1,2,3},toList((k-2):2),toList(s:1));
threeQ = (k,s) -> join({1,3,3},toList((k-2):2),toList(s:1));
-- Pilot includes the largest truncations and all three possible rank jumps.
quartQ = (e,amount) -> testQ("B5-" | toString e,
    join({1,2,3},toList((e-2):4)),
    {y*(y-x^2)*(y-u*x^2)*(y-v*x^2)},amount);
quartQ(6,0);
quartQ(7,1);
quartQ(8,2);
aQ = y^2-x^3*y-x^6*(u+x);
testQ("I5 interior",blockQ(7,4),{x^7*y,x*aQ,y*aQ-v*x^11},2);
bQ = y^2-x^2*y-x^7;
testQ("T71",threeQ(5,4),
    {x^5*y,x*bQ,y*bQ-u*x^4*y-v*x^9,x*z,y*z,z^2-x^4*y},2);
testQ("H45",{1,4,9,16},{w^2-v*(x^3+y^3+z^3-u*x*y*z)},1);

if not pilotOnly then (
    -- One-dimensional controls and a zero-dimensional normalization.
    testQ("B1 finite",{1,2,2,2,1,1,1,1},
        {x^3*y,y^2-u*x^2*y-v*x^5},0);
    testQ("B1 resonance",{1,2,2,2,1,1},
        {x^3*y,y^2-u*x^2*y-v*x^4},1);
    testQ("T23",{1,3,5,7,9},{z^2-v*x*y*(x-y)*(x-u*y)},1);
    testQ("T44",{1,3,4,5},{x*z-u*v*x^2*y,y*z+v*(x^3+y^3)},1);
    testQ("T61",{1,3,3,1,1,1,1},
        {x*y,y*z-v*x^6,y^2-z^2-u*x^6,x^2*z,x*z^2,z^3},1);
    -- Ternary blocks of twos with three quadratic outputs.
    testQ("T70",threeQ(3,0),{x*z,y*z,z^2-x^2*y-v*x*y^2,
        x^3+u*x*y^2,y^3+x^2*y},2);
    testQ("T73a",threeQ(3,1),{x^3*y,x*z,y*z-x^2*y-u*x^4,
        y^2+z^2-v*x^4,x*y^2,y^3},2);
    testQ("T72",threeQ(3,2),{x^3*y,x^2*z,y^2-x^4-u*x^2*y,
        y*z-v*x^2*y,z^2-x^4-x^2*y},2);
    testQ("P4",threeQ(4,0),{x^2*z,y^2-x^4,y*z-x^4,z^2-u*x^2*y-v*x^4},2);
    testQ("T74",threeQ(4,1),{x^4*y,x^2*z,y^2-x^4,y*z-u*x^2*y,z^2-x^4-v*x^2*y},2);
    testQ("T73b",threeQ(4,2),{x^4*y,x^2*z,y^2-x^2*y,y*z-x^5-u*x^3*y,z^2-v*x^6},2);
    scan({5,6,7},k -> testQ("P" | toString k,threeQ(k,0),
        {x^2*z,y^2-x*z-x^4,y*z-x^(k-2)*y-u*x^k,z^2-v*x^(k-1)*y},2));
    -- Narrow two-output rows across three different thresholds.
    scan({{3,1,2},{4,1,0},{4,2,2}},tr -> (
        (k,s,amount) := toSequence tr;
        a := x^(k-1)*y;
        top := x^(k+s);
        testQ("N5a-" | toString(k,s),join({1,3},toList((k-1):2),toList(s:1)),
          {x^k*y,x*z,y^2-u*a-v*top,y*z-top,z^2-a},amount)
        ));
    testQ("N5a nonzero m",{1,3,2,2,2,1},
          {x^4*y,x*z,y^2-u*x^3*y-v*x^5,y*z-x^5,z^2-x^3*y-x^5},1);
    testQ("N5b",{1,3,2,2,2,2,1,1,1},
          {x^5*y,x*z,y^2-x^3*y-x^6*(u+x),y*z-v*x^8,z^2-x^4*y},2);
    -- Binary first cubic defect, including the isolated small indices.
    scan({{5,1},{7,2}},ks -> (
        k := ks#0;
        s := ks#1;
        a := y^2-x^(k-1);
        testQ("I5a-" | toString(k,s),blockQ(k,s),
          {x^k*y,x*a,y*a-u*x^(k-1)*y-v*x^(k+s)},2)
        ));
    scan({{4,2,2},{5,4,3},{6,3,3}},ksr -> (
        k := ksr#0;
        s := ksr#1;
        r := ksr#2;
        a := y^2-x^r*y-u*x^(2*r);
        testQ("I5b-" | toString(k,s),blockQ(k,s),
          {x^k*y,x*a,y*a-v*x^(k+s)},2)
        ));
    scan({2,3},s -> (
        a := y^2-x^2*y-u*x^4;
        testQ("I5c-" | toString s,blockQ(5,s),{x^5*y,x*a,y*a-v*x^4*y},2)
        ));
    testQ("II2-3,3",{1,2,3,3,3,1,1,1},
        {x^4*y,x^3*y^2-u*x^7,y^3-x^2*y^2-v*x^6},2);
    testQ("II2-4,2",{1,2,3,3,3,3,1,1},
        {x^5*y,x^4*y^2,y^3-x^2*y^2-u*x^4*y-v*x^6},2);
    -- II.4 A--E. Input dimensions and coefficients are specified directly.
    aa := y^2-x^2*y-u*x^4;
    testQ("II4A",{1,2,3,3,2,2,1,1},{x^5*y,x^2*aa,y*aa-x^4*y-v*x^6},2);
    bb := y^2-x^4;
    testQ("II4B",{1,2,3,3,3,2,2,2},{x^7*y,x^3*bb,y*bb-x^2*bb-u*x^4*y-v*x^6},2);
    testQ("II4C",{1,2,3,3,2,2,1},{x^5*y,x^2*bb,y*bb-u*x^4*y-v*x^6},2);
    testQ("II4D",{1,2,3,3,3,2,1,1,1},{x^5*y,x^3*bb,y*bb-x^2*bb-u*x^4*y-v*x^6},2);
    testQ("II4E",{1,2,3,3,3,2,2},{x^6*y,x^3*y^2,y^3-x^2*y^2-u*x^4*y-v*x^6},2);
    testQ("II5-3,0",{1,2,3,3,2,2,2},{x^6*y,x^2*bb,y*bb-u*x^4*y-v*x^6},2);
    );
print "All actual powers and the two-column ranks passed";
