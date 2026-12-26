"""Replay this bundle without external data or Python libraries.

python3 -B replay.py
python3 -B replay.py --full
"""
from argparse import ArgumentParser
from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from math import comb
from pathlib import Path
import re

from modality import decision, terminal_modality
from crosscheck import admissible, atlas_order
from finite_type import is_finite_type
from validate import direct, letter
import check_threshold
import word_check
import lengths

HERE = Path(__file__).resolve().parent


def check_manifest():
    root = HERE
    seen = set()
    for line in (root/"MANIFEST.sha256").read_text(encoding="utf8").splitlines():
        digest, path = line.split("  ", 1)
        file = (root/path).resolve()
        assert root in file.parents and file not in seen and file.is_file(), path
        assert sha256(file.read_bytes()).hexdigest() == digest, path
        seen.add(file)
    print("Files verified against the manifest", len(seen))


def small_table():
    result = ["length\tH\tmodality\tpositive_row\tproof_route"]
    for h in sorted(admissible((1,),14),key=atlas_order):
        d = decision(h)
        assert direct(h) == d.at_most_one, h
        row = letter(h) if d.dimension == "1" else "-"
        result.append("\t".join((str(sum(h)), ",".join(map(str,h)),
                                 d.dimension,row,d.route)))
    return "\n".join(result)+"\n"


def test_small():
    table = small_table()
    assert table == (HERE/"through-15.tsv").read_text(encoding="utf8")
    labels = Counter(x.split("\t")[2] for x in table.splitlines()[1:])
    assert labels == {"0":178, "1":72, "2":3, ">=2":509}
    assert [decision((1,2,3,2)+(1,)*s).dimension for s in range(5)] == list("11010")
    assert [decision((1,3,2,2)+(1,)*s).dimension for s in range(3)] == list("021")
    assert decision((1,4,9,16)).dimension == "1"
    assert decision((1,3,3,2)).dimension == ">=2"
    for classify in (decision, terminal_modality):
        for bad in [(1,0), (1,2,2,3), (1,3,5,8)]:
            try:
                classify(bad)
            except ValueError:
                continue
            raise AssertionError(bad)
    assert lengths.counts(35) == (51,31,82)
    print("All 762 inputs through length 15 and boundary examples passed")


def test_terminal():
    ones = set()
    tested = 0
    for n in range(1, 7):
        for d in range(2, 7):
            prefix = tuple(comb(n+i-1, i) for i in range(d))
            values = []
            for q in range(1, comb(n+d-1, d)+1):
                h = prefix + (q,)
                mu = terminal_modality(h)
                assert mu is not None and mu >= 0, h
                assert (mu == 0) == is_finite_type(h), h
                assert (mu <= 1) == direct(h), h
                assert decision(h).dimension == (str(mu) if mu <= 1 else ">=2"), h
                if mu == 1:
                    ones.add(h)
                values.append(mu)
                tested += 1
            assert values[-1] == 0 and values[:-1] == values[-2::-1], prefix
    assert ones == {(1,3,3), (1,4,2), (1,4,8), (1,2,3,2), (1,3,6,1),
                    (1,3,6,9), (1,2,3,4,1), (1,2,3,4,4)}
    assert terminal_modality((1,5,2)) == 2
    assert terminal_modality((1,3,6,5)) == 17
    assert terminal_modality((1,2,3,4,5,3)) == 6
    for h in [(1,), (1,4), (1,3,2,2), (1,3,2,2,1), (1,4,9,16),
              (1,2,3,4,1,1), (1,3,3,2)]:
        assert terminal_modality(h) is None, h
    print(f"Terminal cases verified on {tested} inputs, including {len(ones)} profiles of modality one")


def test_samples():
    lines = (HERE/"Witness.txt").read_text(encoding="utf8").splitlines()
    assert len(lines)==41 and lines[-1]=="All actual powers and the two-column ranks passed"
    wanted = {name:(n,e,len(rels)) for name,n,e,rels in word_check.sample_cases()}
    assert len(wanted)==40
    jumps = Counter()
    for line in lines[:-1]:
        match = re.fullmatch(r"\((.*), \{([0-9, ]+)\}, (\d+), (\d+), (\d+), (\d+), (\d+)\)",line)
        assert match,line
        name,values,*ranks = match.groups()
        n,e,nrels = wanted.pop(name)
        h = tuple(map(int,values.split(", ")))
        size,mults,r,aug,jump = map(int,ranks)
        assert h[1]==n and len(h)==e+1
        assert size == comb(n+e,n) and mults == nrels*comb(n+e-2,n),name
        assert jump==aug-r and 0<=jump<=2,name
        dim = decision(h).dimension
        if dim != ">=2":
            assert jump <= int(dim),name
        jumps[jump] += 1
    assert not wanted and jumps=={0:3,1:7,2:30}
    print("All 40 transcript rows, sizes and bounds checked")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled, without -O")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true")
    args = parser.parse_args()
    check_manifest()
    test_small()
    test_terminal()
    test_samples()
    if args.full:
        output = StringIO()
        with redirect_stdout(output):
            check_threshold.check()
        assert output.getvalue() == (HERE/"counts.txt").read_text(encoding="utf8")
        print("All admissible inputs through length 43 agree with counts.txt and the union test")
        lengths.check()
        word_check.check()
    print("All requested checks passed")


if __name__ == "__main__":
    main()
