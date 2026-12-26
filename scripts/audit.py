#!/usr/bin/env python3
"""Audit labels and cross-references across manuscript/sections/*.tex."""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SEC = os.path.join(ROOT, "manuscript", "sections")
MAIN = os.path.join(ROOT, "manuscript", "main.tex")

REQUIRED = [
    "eq:terminal-derivations", "eq:polar-coordinate", "ex:terminal-monomials",
    "subsec:signed-quartic", "lem:fixed-output", "cor:regular-pencil",
    "lem:singular-pencil", "lem:ternary-cubic",
    "thm:terminal-formula", "lem:terminal-finite-pencil", "cor:terminal-diagram",
    "ex:quartic-diagram", "app:terminal", "prop:presentation-parameters",
    "cor:generic-conjugacy", "lem:terminal-drops", "lem:terminal-cubics",
    "lem:terminal-quadrics", "prop:terminal-saving",
    "sec:modality", "thm:modality", "lem:counting", "prop:finite-iff-zero",
    "lem:differential-test", "prop:admissibility", "sec:presentations",
    "prop:presentation", "lem:row-change", "lem:selector-comparison",
    "lem:enlargement", "thm:quadratic", "prop:e-two", "lem:binary-growth",
    "lem:scalar-tail", "thm:binary", "thm:row-B", "thm:row-C",
    "lem:squarefree", "thm:ternary-core", "thm:ternary-b1", "thm:ternary-b2",
    "thm:three-two-finite", "prop:three-two-tail", "thm:row-E", "thm:row-F",
    "thm:exact-two", "prop:h2-two-many", "thm:higher", "thm:count-one",
    "thm:count-at-most-one", "thm:finite-list", "app:dependencies",
    "app:computations", "thm:main", "sec:assembly", "sec:introduction",
    "tab:main-rows", "tab:row-B", "tab:row-C", "eq:G-isolated",
    "sec:finite-templates", "lem:full-truncation-finite", "lem:f2-finite",
    "lem:f12-finite", "sec:counts", "sec:higher", "sec:narrow-two",
    "sec:ternary-large", "sec:ternary-tail", "sec:three-two-outputs",
    "sec:quadratic-two-generator", "sec:binary-defect-four",
    "lem:scalar-chain", "prop:infinitesimal-lifting", "app:lean", "cor:counts",
    "sec:binary-two-cubic", "sec:binary-three-cubic", "app:finite-list",
]


def main():
    files = sorted(f for f in os.listdir(SEC) if f.endswith(".tex"))
    labels = {}
    refs = []
    for f in files:
        text = open(os.path.join(SEC, f), errors="replace").read()
        for m in re.finditer(r"\\label\{([^}]*)\}", text):
            labels.setdefault(m.group(1), []).append(f)
        for m in re.finditer(r"\\(?:ref|eqref|pageref|autoref)\{([^}]*)\}", text):
            refs.append((m.group(1), f))
        for m in re.finditer(r"\\cite[pt]?(?:\[[^\]]*\]){0,2}\{([^}]*)\}", text):
            for key in m.group(1).split(","):
                refs.append(("CITE:" + key.strip(), f))
    dups = {k: v for k, v in labels.items() if len(v) > 1}
    print("FILES:", ", ".join(files))
    print("labels:", len(labels), " refs:", len(refs))
    if dups:
        print("DUPLICATE LABELS:")
        for k, v in sorted(dups.items()):
            print("  ", k, v)
    missing = [r for r, f in refs if not r.startswith("CITE:") and r not in labels]
    print("UNDEFINED REFS:", sorted(set(missing)) if missing else "none")
    missing_req = [r for r in REQUIRED if r not in labels]
    print("MISSING REQUIRED:", missing_req if missing_req else "none")
    # citation keys
    bib = open(os.path.join(ROOT, "manuscript", "refs.bib")).read()
    keys = set(re.findall(r"@\w+\{([^,]+),", bib))
    bad = sorted(set(r[5:] for r, f in refs if r.startswith("CITE:") and r[5:] not in keys))
    print("BAD CITE KEYS:", bad if bad else "none")
    usedcites = sorted(set(r[5:] for r, f in refs if r.startswith("CITE:")))
    print("UNUSED BIB KEYS:", sorted(keys - set(usedcites)) or "none")
    return int(bool(dups or missing or missing_req or bad))


if __name__ == "__main__":
    sys.exit(main())
