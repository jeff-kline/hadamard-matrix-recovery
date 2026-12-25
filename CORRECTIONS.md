# Corrections

## Versions

- 1.0.0: admitted 25 December 2026; tag `v1.0.0` (commit 5476a7a), version DOI [10.5281/zenodo.25633195](https://doi.org/10.5281/zenodo.25633195). The tagged reading copy reads "Release candidate" on its title page and in its running head; the living copy shows the version and the DOI. There is no earlier published version to correct.

## Current revision

- Theorems 1 and 2 now cover every preselected sign Hadamard matrix. The flip decoder handles every fixed bound below the transition in Theorem 5, including 14.257%. It uses a common independent flip probability or a uniform fixed count. The earlier small-rate deterministic decoder allowed heterogeneous probabilities and had a different failure bound. Those additional properties are outside Theorem 2.
- The square expansion in Part S replaces the symmetry argument. Part V includes the direction estimate, clipping proof, four-pair calculation at 10%, convex optimization, unknown-rate selection and fixed-count argument.
- Part S separates the finite-order remainder in the pin-only case. Part V corrects the factor of two in the line variance bound. Neither change alters the rate.
- Part G adds Theorem 7 for growing-degree erasure scores with data-dependent coefficients. Its sign bound concerns direct rounding.
- Part S adds Corollary 3: Proposition 1 holds with constant one, by the tensor power trick. Part G cites it for the squared estimate with constant one, which it previously read off the proof of Proposition 1. Part F states its spectral formula for every $v>0$, as Part G uses it; the derivation is unchanged. Two citations were narrowed to what the sources show (principal component pursuit; Hadamard completion by projections). After a prior-art rescan the paper credits Kolpakov's deterministic decoder for fewer than $n/2$ arbitrary sign errors and cites Schramm and Wein, Montanari and Wein, and Mingo and Speicher for related bounds.
- The abstract's sentence on Theorem 6 now names its independence hypothesis and limits the scores to those built from the algorithms' spectral and entrywise steps, which lie in the class of Theorem 6; its sentence on Theorem 7 states the density range and both conclusions. Part S notes that restriction to the observed or missing cells is an odd product. Part V and Part G received wording errata; no theorem changed.
- The verification directory now covers the current paths.
- The Lean formalization in `lean/` is part of version 1.0.0. The abstract, the README section *Formal verification* and the paper's section of the same name say what it covers.

## Earlier private revisions

The following notes use the numbering and part names current at the time.

- A literature search for Parts V and S was added to the [search record](audit/P1-SEARCH-LOG.md#convex-decoding-and-the-symmetry-extension). *Relation to earlier work* now compares the convex decoder with semidefinite recovery in community detection and $\mathbb Z_2$ synchronization. The validation split in Part S now credits data fission and data thinning.
- The abstract and introduction were rewritten to explain the three guarantees and the mechanism behind each. The introduction now compares the convex decoder with sparse-error decoding and robust principal component analysis. *Relation to earlier work* now states what Kline (2019) recovers and cites Kline's proof of the conjecture of He et al. The README introduction repeats the abstract.

- The combined draft adds the convex decoder in Part V and the symmetry result in Part S. It states all three headline percentages as fractions of corrupted entries and treats uniform counts as well as independent errors. The fixed-count argument for the higher flip rates uses a finer simulation grid and four disjoint row pairs.

- Part T treats the comparison of a leaf with a negative singleton separately and records the correct pairing of ports when two traversals disagree.
- Part C distinguishes the signed physical primitive from its standardized value after multiplication by the true signs. Part R explains why a positive singleton cannot remain in the Gaussian channel.
- Part D now reports the consequence of the rational inequality to three decimal places, $L(p)>0.136$, throughout. The [exact arithmetic check](verification/sign_bound.py) verifies the last comparison.
- Part R gives the sampling coupling directly. Appendix A includes the correction proof.
- After the integrated examination we clarified the quantifier on the recovery algorithm, the limiting error in the abstract and two approximation arguments in Part L. The historical discussion now distinguishes sign flips from erasures and list decoding from unique recovery. Part F identifies the Gaussian shrinker in the convention of Troiani et al.

- An earlier revision expands the transfer argument in Part T, numbers the joint law in Part C, adds the channel comparison and noise thresholds in Part N and works out the cubic flip example. The Part D checker now recomputes the spectral lower bound it uses. The two original erasure results are now Theorems 1 and 3.

## Policy

Record each correction here with its date, affected version, location, effect on the claims and replacement text. Preserve existing tags and archived files. A substantive change gets a new version linked to the version it supersedes. If a result has to be withdrawn, mark the withdrawal in the README and here, state the reason and identify any affected conclusions.
