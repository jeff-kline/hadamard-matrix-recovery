# Checking the calculations

From the top level of the repository, create a dedicated environment with a managed Python installation. The base interpreter is used only to create the environment. CPython 3.10.3 was used for this draft. The checkers require Python 3.10 or newer and [no external Python packages](../requirements.txt).

```sh
python3.10 -m venv .venv
.venv/bin/python -B -c 'import sys; assert sys.prefix != sys.base_prefix and __debug__'
make check
```

The [driver](check.sh) stops on any failure. Keep assertions enabled. The full run may take a few minutes depending on the machine. All files are local. Each of the three grid logs and the three flip logs is regenerated in a temporary file and compared byte for byte.

| Paper | Calculation | Expected result |
|---|---|---|
| R, Sections 1 and 2 | [Schur complements](certify.py) and [integer determinants](R.independent.py) | With $p=107/250$, degrees 25 and 7, 71 updates give $v=17/10^6$, then $s\le 1/1000$. |
| F, Sections 2 and 3 | [Directed enclosures](bracket.py) | Reproduces [bracket.log](bracket.log) byte for byte. At $v=21/25$ the lower comparison uses $p=0.42480$. At $p=0.42499$ the upper test ends at $0.201570$ after 480 comparisons. |
| F, Section 2 | [Rational continuation](tailcheck.py) | From $1/4$ the four successive upper numerators in millionths are 152530, 58511, 8786 and 200. |
| F, Sections 2 to 4 | [Second implementation](F.recheck.py) | Reads the proposed transitions and recomputes the inequalities, continuation and sampling slack. The minimum reciprocal margin occurs at zero-based index 230 and exceeds 0.00005795. |
| D, numerical consequence | [Rational sign bound](sign_bound.py) | Recompute the lower spectral enclosure at $v=21/25$ with the Part F routine, verify that it is at least $0.36976366$, then check that the sign bound exceeds $0.136$. |
| N, Section 5 | [Binary symmetric checks](channels.py) and [log](channels.log) | A barrier at squared reliability 0.510 and variance 27/40. At 0.511, 311 transitions reach 0.205890. From 0.21 the exact rational continuation gives 153091, 56542, 2268 and 1 in millionths. |
| N, Section 6 | [Gaussian checks](channels.py) in Gaussian mode and [log](gaussian.log) | A barrier at signal-to-noise ratio 0.781 and variance 18/25. At 0.783, 193 transitions reach 0.074183, below the same 0.21 continuation. |
| N, Sections 5 and 6 | [Second implementation](F.recheck.py) | Rechecks both barriers and all 504 additional transitions. The minimum reciprocal margins exceed 0.00033039 and 0.00010798 respectively. The four rational steps in N use the primary checker only. |
| S | [Diagram tests](flips/diagrams.py) | Reproduce [the counts](flips/diagrams.log) on 13,316 small histories, 1,400 seeded samples and 59 designed examples. |
| V, Section 1.1 | [Four-pair descent](flips/descent.py) | Starting from $q=956963099/1500000000$, obtain variance bounds of 366545, 189479, 42466 and 304 in millionths. Compare with [the log](flips/descent.log). |
| V, Sections 3.2 and 4 | [Word and covariance check](flips/check.py) | Verify $V=92821/120625$, $\kappa=-8807798/23280625$, the bound below 0.934, the objective budget, the conversion to 14.257% and both conditional means in 24 split laws. See [the log](flips/check.log). |
| G, Section 3.1 | [Sparse cubic](sparse.py) | Check alternating moments through degree six and the variance formula at eight rational inputs, then the closed form of the loss at 18 densities. |

The first line of the Part F grid log reports the lower and upper spectral endpoints and the lower scalar endpoint in units of $10^{-8}$. Each subsequent data line gives the transition index, incoming and outgoing upper numerators in millionths, and the mesh size. The final line records the count and last numerator. The Part N logs give the two spectral endpoints and the scalar lower endpoint in the same units, then the grid in the same format and a summary. The binary symmetric log ends with an additional continuation result. The driver runs the same script once without arguments for sign flips and once with the argument `gaussian`.

The second implementation uses a different spectral mesh and peak bound, a 1536-interval Simpson rule, repeated squaring for exponential bounds and the Machin identity for bounds on π. It imports none of the other checkers. The distinct implementations were produced with AI assistance in the same project. Agreement tests the computations. The analytic inequalities, asymptotic probability bounds and bit complexity require the [proof](../paper/main.pdf).

The checks do not implement the decoding algorithms or establish the asymptotic probability estimates. The flip proof conditions on the count at the end of Part V, Section 4. The diagram tests are finite examples. Seeded sampling can vary between Python versions. Use CPython 3.10.3 for exact reproduction of the archived logs.

## Rebuilding the paper

From the root, run `make verify` before rebuilding. The command compares files with [MANIFEST.sha256](../MANIFEST.sha256). The command `make paper` runs pdfLaTeX three times in a temporary directory and replaces the PDF. It requires a TeX installation with the packages listed at the top of [main.tex](../paper/main.tex), including microtype, booktabs and hyperref. A different TeX distribution may produce different bytes.

## Lean

The Lean formalization is in [`lean/`](../lean/). From the root, `make lean` builds it with the pinned toolchain and compares its axiom report with [evidence/lean-axioms.txt](../evidence/lean-axioms.txt). The README section [*Formal verification*](../README.md#formal-verification) lists what is formalized, and [VERIFICATION.md](../VERIFICATION.md) names the CI run behind the pinned report.
