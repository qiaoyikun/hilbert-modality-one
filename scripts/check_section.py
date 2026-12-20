#!/usr/bin/env python3
"""Standalone compile check for one manuscript section.

Usage: python3 scripts/check_section.py manuscript/sections/04-quadratic-two-generator.tex

The section is compiled in a temporary directory against the real preamble.
References to labels and citations defined in other sections are undefined
warnings here; errors, missing macros and bad math are still reported.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MS = os.path.join(ROOT, "manuscript")


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    src = os.path.abspath(sys.argv[1])
    if not os.path.exists(src):
        print(f"missing: {src}")
        return 2
    with tempfile.TemporaryDirectory(prefix="modality-check-") as tmp:
        shutil.copy(os.path.join(MS, "preamble.tex"), os.path.join(tmp, "preamble.tex"))
        shutil.copy(os.path.join(MS, "refs.bib"), os.path.join(tmp, "refs.bib"))
        shutil.copy(src, os.path.join(tmp, "section.tex"))
        wrapper = "\n".join(
            [
                r"\input{preamble}",
                r"\begin{document}",
                r"\input{section}",
                r"\bibliographystyle{plainnat}",
                r"\bibliography{refs}",
                r"\end{document}",
                "",
            ]
        )
        with open(os.path.join(tmp, "wrapper.tex"), "w") as f:
            f.write(wrapper)
        cmd = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "wrapper.tex"]
        for i in range(2):
            p = subprocess.run(cmd, cwd=tmp, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        log = ""
        logpath = os.path.join(tmp, "wrapper.log")
        if os.path.exists(logpath):
            with open(logpath, errors="replace") as f:
                log = f.read()
        if p.returncode != 0:
            print("FAILED: pdflatex returned", p.returncode)
            errs = [ln for ln in log.splitlines() if ln.startswith("!") or "Error" in ln or "Undefined control" in ln]
            print("\n".join(errs[:40]))
            print(p.stdout[-4000:])
            return 1
        warns = []
        for ln in log.splitlines():
            if re.search(r"Overfull \\hbox|Underfull \\hbox|LaTeX Warning: (Reference|Citation)|Undefined control|Missing \$|Unicode character|There were undefined references", ln):
                warns.append(ln)
        print("OK:", os.path.basename(src), "-", len(log.splitlines()), "log lines")
        for w in warns[:30]:
            print("  ", w)
        # count pages
        m = re.search(r"Output written on wrapper\.pdf \((\d+) pages?", log)
        if m:
            print("   pages:", m.group(1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
