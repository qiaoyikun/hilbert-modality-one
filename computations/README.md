# Portable checks

Everything here except the optional Macaulay2 run uses the Python 3 standard library. Use Python 3.10 or later with assertions enabled. Run the commands below from the `computations/` directory containing `MANIFEST.sha256`. The [decision procedure](modality.py) also works on its own.

~~~sh
python3 -B replay.py
python3 -B modality.py 1 3 2 2 1
python3 -B modality.py 1 3 2 2 1 1
python3 -B modality.py 1 4 9 16
python3 -B modality.py --terminal 1 3 6 5
python3 -B lengths.py 35
python3 -B lengths.py 15 --list
python3 -B replay.py --full
~~~

The input starts with the unit. Omit trailing zeros. The program rejects inadmissible inputs. The first three decisions are respectively 2, 1 and 1. At length 35 the counts are 51 finite and 31 one-parameter functions, for a total of 82.

The default command and `decision(H)` retain the threshold labels and references of the [table](through-15.tsv). The label `>=2` records a lower bound. The label `2` is reserved for the three-generator cases proved sharp in [Theorem 11.4](../manuscript/sections/11-narrow-two.tex).

For a last degree $d\ge 2$ with all earlier layers full, `--terminal` gives the **exact modality** by [Theorem 3.8](../manuscript/sections/terminal.tex). With $n=H_1$, $q=H_d$ and $r=\binom{n+d-1}{d}-q$, the answer is $\max(0,qr+1-n^2)$. Thus the fourth command gives 17, since $q=r=5$ and $n=3$. The function `terminal_modality(H)` returns this integer, including zero for a full truncation. For an admissible input outside the theorem it returns `None` and the flag reports a scope error. Both Python functions raise `ValueError` for inadmissible inputs.

## What each check tests

* [replay.py](replay.py) verifies the SHA-256 manifest, rebuilds [the table through length 15](through-15.tsv), tests boundary examples and checks the forty transcript rows and matrix sizes. The full option also runs the next three tests. Replay the manifest on the original extracted files before editing them.
  The default replay also checks all 1,688 terminal inputs with $1\le n\le 6$ and $2\le d\le 6$. It compares the zero and at-most-one tests with [finite_type.py](finite_type.py) and [validate.py](validate.py), checks the eight profiles of modality one and tests symmetry under exchanging positive $q$ and $r$.
* [check_threshold.py](check_threshold.py) streams **all 1,567,257 admissible functions through length 43**. It compares [modality.py](modality.py), the [short union test](validate.py), the earlier [finite classifier](finite_type.py) and separate finite and positive generators. [crosscheck.py](crosscheck.py) uses lexicographic monomials for admissibility. The output must equal [counts.txt](counts.txt). The 1,341 zero and 825 positive functions are disjoint. The complement has 1,565,091 functions, including 115 with the stronger label `2`. The script also exercises 6,512 boundary inputs through $k=120$ and checks the generating-function numerator and all coefficients through length 120.
* [lengths.py](lengths.py) with `--check` compares [the formulas in Section 15](../manuscript/sections/14-counts.tex) with 68,005 listed functions through length 256 and checks the two arithmetic corrections by direct enumeration to 100,000 in their stated ranges.
* [word_check.py](word_check.py) works over $\mathbb Q(u,v)$ with integer polynomial elimination. It regenerates the actual Hilbert functions and both ranks for all forty named families in [Witness.txt](Witness.txt). [Hand-checks.md](Hand-checks.md) explains the rank test and several delicate examples.

The TSV columns give length, comma-separated entries including the unit, threshold result, row A–G when applicable, and the corresponding result in the mathematical paper. Its order is by length, embedding dimension, last degree and remaining entries. There are 178 finite, 72 one-parameter and 512 remaining functions through length 15. The labels concern the maximum over the whole stratum of algebras with the given function. They give no enumeration of the individual algebras.

## Optional independent Macaulay2 calculation

The source [witnesses.m2](witnesses.m2) is the readable list of defining equations. Run this command inside `computations/`. The transcript was generated with Macaulay2 1.26.06.

~~~sh
M2 --no-threads -q --silent --no-prompts --stop --no-debug \
    -e 'pilotOnly=false; load "witnesses.m2"; exit 0'
~~~

Each tuple records the label, Hilbert function, number of words, number of relation-multiple columns, substitution rank $r$, augmented rank $r_+$ and jump $r_+-r$. The jump frequencies at $0,1,2$ are $3,7,30$ respectively. The numbers apply generically **in the family tested**. A positive jump provides a lower bound by [the differential test in Section 2](../manuscript/sections/02-modality.tex). A zero jump can occur inside a Hilbert function of modality one. In particular, the two N5a tests for $(k,s)=(4,1)$ give $14\to14$ at $m=0$ and $14\to15$ at $m=1$. Neither a finite computation nor agreement of two programs proves an upper bound for every stratum or an assertion at unbounded length.

For the mathematical proof and crosswalk see [the repository guide](../README.md).
