# P1 rescan, 24 December 2026 (about 18:30–18:55 UTC)

Extends `audit/P1-SEARCH-LOG.md` to the unrestricted flip decoder (Part V), Part G and Part S, and refreshes the rest. No Python was run. Queries carried no author name, title, percentage or threshold. One web query (W5) did include the exponent `n^{1/4}` of the bias bound.

**Bottom line.** No earlier result was found for any of the five claims in the corpus searched. Three kinds of related work should be added to the bibliography (section 3). This is not a priority guarantee: several channels were not searched (section 4).

## 1. Searches

All on 2026-12-24.

| Venue | Query | Hits screened | Relevant |
|---|---|---|---|
| Hexagon `/rss/all` | feed (50 items, 16:08–18:23 GMT) | 50 titles, keyword filter | none |
| Hexagon `/list/2612?page=1..30` | all pages | 7098 records, title filter; 111 matched the broad filter; 252 ids are above 2612.07004, the last log's cutoff | only known or own works (2612.04791, 04862, 07239, 07240) |
| aiXiv `/api/v1/papers?q=` | Hadamard matrix recovery | 7 | none |
| aiXiv | Hadamard sign flips | 11 | 2611.03103 (Gram repair and rounding; not a random-error decoder) |
| aiXiv | Hadamard erasures | 1 | none |
| aiXiv | Hadamard matrix completion | 24 | 2611.03103 only |
| aiXiv | Hadamard denoising | 0 | none |
| aiXiv | exact recovery sign matrix | 25 | none |
| aiXiv | low-degree polynomial lower bound matrix completion | 9 | none |
| aiXiv | orthogonal matrix denoising | 0 | none |
| aiXiv | approximate message passing deterministic matrix | 3 | none |
| aiXiv | Hadamard decoding | 3 | none |
| aiXiv | diagram expansion Hadamard | 1 | none |
| aiXiv | extensive rank matrix completion | 4 | none |
| arXiv `/list/{math.CO, cs.IT, math.PR, cs.DS, stat.ML}/2026-12` and `/recent` | full December listings | 4188 distinct titles, keyword filter; 8 abstracts opened (2612.25699, 33678, 05894, 32051, 07768, 34517, 2610.28971, 05327) | none bears on a claim |
| Web search W1 | exact recovery Hadamard matrix from random sign flips polynomial time algorithm 2026 | 10 links | own counting repo only |
| W2 | recover unknown orthogonal sign matrix from corrupted entries, convex relaxation, spectral and max norm | 10 | robust PCA family only |
| W3 | low-degree polynomial lower bound matrix completion orthogonal matrix, deterministic signal, data-dependent coefficients | 9 | 2008.02269 |
| W4 | low-degree lower bounds matrix denoising rotationally invariant extensive rank 2026 | 9 | 2402.16719 (already cited) |
| W5 | diagram expansion Hadamard bias of polynomial iterative algorithm, i.i.d. noise, entrywise bound n^{1/4} | 9 | none |
| W6 | AMP universality deterministic Hadamard, Bernoulli mask, entrywise recovery, alternating denoisers 2026 | 9 | 2604.11729 (cited), 2610.28971 |
| W7 | optimal first-order methods, matrix completion beyond low rank, flat orthogonal matrix | 10 | none |
| W8 | square diagrams Hadamard four-cycle expansion, pinned bound, polynomial matrix products | 10 | none |
| W9 | December 2026 full-rank sign matrix completion, exact reconstruction, erased entries | 9 | none |
| W10 | growing-degree polynomial estimators, data-dependent coefficients, orthogonal matrix sampled entries | 9 | 2402.16719 |
| W11 | exact recovery, constant-magnitude entries, sign corruptions, full rank Hadamard | 10 | robust PCA family only |
| W12 | decoding corrupted Hadamard matrix, constant fraction of random errors | 9 | none (Hadamard-code list decoding is a different object) |
| W13 | Mingo Speicher sums associated to graphs of matrices | 10 | 0909.4277 |
| `gh search repos` (11 queries) | hadamard + recovery / noise / sign flips / erasures / matrix completion / denoising; recover hadamard matrix; low-degree lower bound matrix completion; orthogonal matrix denoising message passing; semidefinite exact recovery hadamard | 0 results each | none |
| `gh search repos "hadamard decoder"` | | 4 | none |
| `gh search repos hadamard --sort updated` | 100 newest, those updated after 23 Nov | names and descriptions | none |
| `gh search code` (10 queries) | hadamard with: sign flips recover; erasures recovery; denoising polynomial score; completion random entries; operator norm convex relaxation recover; pinned diagram square bias; low-degree lower bound completion; AMP erasures; Mathlib erasure recovery; flip decoder | 0 each (control `hadamard sylvester` returned results) | none |
| `gh api` | butson_towers (last push 2026-12-10), arithmetic-reconstruction (last commit 2026-12-15), owners' recent repos | commit and file lists | the decoder notes under section 3 |
| `gh search issues` | two solved-conjectures repos × recovery / erasure / flips / denoising | no output | none |
| Zenodo API | Hadamard AND recovery (53 total, 25 newest screened) | 25 | none beyond own works and 2612.04791 |
| Zenodo API | Hadamard AND flips (10) | 10 | none |
| Zenodo API | Hadamard AND erasures (2) | 2 | none (2612.04791, cited) |
| Zenodo API | Hadamard AND completion (37) | 25 | none beyond own works and 2612.04791 |
| Zenodo API | Hadamard AND denoising (4) | 4 | none |
| Zenodo API | low-degree AND matrix completion AND lower bound (30) | 25 | none |
| OpenAlex citers | 2604.11729 | 6 of 6, by title | none; 2610.28971 and 2610.05327 are AMP universality |
| OpenAlex citers | 2404.07881 | 11 of 11, by title | 2604.11729 (cited), 2512.07816, 10.1145/3717823.3718294 |
| OpenAlex citers | 2611.29179 | 0 | none |
| Semantic Scholar citers | 2611.29179 | empty list returned | none |
| Local clones and sources under `reviews/` | regex for flip/erasure/decoding/recovery, pinned diagram, semi-random, low-degree completion | matching files spot-checked, plus the butson_towers notes | the decoder notes under section 3 |

## 2. Findings per claim

### Erasure recovery (constant fraction of random erasures, any fixed H)
**Verdict: NO EARLIER RESULT FOUND.**
Closest: Kline 2019 (inversion at a vanishing erasure fraction, cited); the cubic note in butson_towers (vanishing fraction of flips, implies vanishing-fraction erasures, cited); arbitrary erasures at most linear in n (Hexagon 2612.04791, cited); uniqueness without an algorithm (Hexagon 2612.04862, own, cited). None reaches a constant fraction. The new arXiv completion result 2612.05894 concerns nuclear norm at O(μ n r log n) samples for low rank; at r = n that bound exceeds n² (my inference), so it gives nothing here.

### Flip decoder (unknown constant rate, unknown locations)
**Verdict: NO EARLIER RESULT FOUND.**
Closest Hadamard-specific work, all in butson_towers:
- `cubic_sign_decoder.md`: "this single update recovers H from independent, unmarked sign flips of probability p≤c/log n" (cited).
- `hadamard_decoding_radius.md`: "A deterministic polynomial-time test decides whether an ordinary Hadamard matrix differs from X in fewer than n/2 entries. It recovers the matrix with its original labels and signs. The errors may occur anywhere." Adversarial errors, but fewer than n/2 of n² entries. **Not cited.**
- `parseval_sign_repair.md`: errors confined to a rows with at most s per row, 2as<n. Weaker than the previous item in scope here. Not cited.

Differences: these correct a vanishing fraction; the paper claims a constant fraction. Convex decoding of constant-fraction errors (Candès–Tao, robust PCA, cited) needs random codes or low rank. https://github.com/sashakolpakov/butson_towers/tree/main/theory/proofs

### Optimality within the two fixed classes
**Verdict: NO EARLIER RESULT FOUND** for these risks and thresholds under a fixed Hadamard signal.
Closest: Celentano–Montanari–Wu (first-order methods, Gaussian models) and Dudeja–Liu–Ma (rotationally invariant noise), both cited. Montanari–Wein, arXiv:2212.06996, not cited: "no estimator in the (broader) class of constant-degree polynomials can surpass AMP" — rank-one signal, Gaussian noise, random prior. Semerjian 2402.16719 (cited) concerns invariant priors. The type of statement is established; the model is different.

### Part G (adaptive polynomial erasure scores of growing degree)
**Verdict: NO EARLIER RESULT FOUND.** Method-level precedent exists and is not cited.
- Schramm–Wein, arXiv:2008.02269: "we give a user-friendly lower bound for the best possible mean squared error achievable by any degree-D polynomial", for random-prior "signal plus noise" problems.
- Montanari–Wein, arXiv:2212.06996: quoted above, constant degree.
- Sohn–Wein, "Sharp Phase Transitions in Estimation with Low-Degree Polynomials", doi:10.1145/3717823.3718294: estimation lower bounds for planted submatrix, spiked Wigner and others.

Differences: Part G has a fixed deterministic H, data-dependent scalar coefficients, and row and column fits at readout; it covers only programs built from two products, so it is **not** a bound over all degree-d polynomials of the observations. A reader from the low-degree literature will ask for that comparison (inference). The paper should not be worded as a "low-degree lower bound" without this qualification.

### Part S (bias bound for square diagrams, any Hadamard H)
**Verdict: NO EARLIER RESULT FOUND** for a finite-order, all-positions bound uniform over every real Hadamard matrix. Diagram methods as such are not new.
- Gorini–Jones–Kunisky–Pesenti, 2604.11729 (cited): "We calculate the traffic distribution for the first non-trivial deterministic matrices, including (minor variants of) the Walsh-Hadamard and discrete sine and cosine transform matrices." Limits for particular families, input matrix itself deterministic; the paper's object is the expectation over cellwise noise on an arbitrary H. Abstract read only.
- Jones–Pesenti, 2404.07881 (cited): Fourier diagrams for i.i.d. input.
- Mingo–Speicher, arXiv:0909.4277, not cited: "an optimal upper bound for sums of products of matrix entries" with indices constrained equal, read off a graph. Generic operator-norm bounds for unpinned sums. Inference: they do not give the pinned n^{1/4} Frobenius error, since they use no Hadamard sign cancellation beyond the norm; I read the abstract only, so a referee-level comparison is open.

## 3. Works not cited that the paper should cite

1. **Kolpakov, `hadamard_decoding_radius.md`** (butson_towers, file first committed 2026-12-04, commit 640bcc4). The introduction's "What was known" lists earlier polynomial-time guarantees and omits deterministic decoding of fewer than n/2 arbitrary flips. It is the flip analogue of the arbitrary-erasure results the paper does discuss, and the project's own rule is to credit notes it finds. Add to "What was known" and Relation to earlier work. `parseval_sign_repair.md` may be mentioned with it. Found by a local grep of a public clone.
2. **Schramm–Wein (2008.02269)** and **Montanari–Wein (2212.06996)**: the standard precedents for polynomial-degree MSE lower bounds; needed for Part G. Sohn–Wein is optional.
3. **Mingo–Speicher (0909.4277)**: standard graph-indexed sum bounds; needed next to Proposition 1 of Part S.

Optional, not required: 2610.28971 (AMP universality under fourth moments); Hexagon 2612.07239 (own completion paper, low-rank signals).

`audit/P1-SEARCH-LOG.md` and its scope note ("A fresh priority check of those claims remains outstanding") need updating with this rescan.

## 4. Searches NOT PERFORMED

- **arXiv keyword search and API** (`arxiv.org/search`, `export.arxiv.org/api`): robots.txt disallows them; not scripted. Coverage is listing titles plus web search.
- **arXiv categories** cs.LG, math.ST, math.OC, eess.SP, cs.CC, and listings before December: not browsed. cs.LG and math.ST are the likeliest places for an overlap with Part G or the fixed-class results. Title filtering cannot find results buried inside a paper.
- **Semantic Scholar citers of 2604.11729 and 2404.07881**: HTTP 429 on every attempt. OpenAlex was used, and its citation coverage is incomplete.
- **Hexagon** search and `/api/query`: disallowed. Months before December were not re-listed (covered by the earlier title snapshot).
- **Google Scholar, MathSciNet, IEEE Xplore, GitLab, Codeberg, OSF, Figshare**: not searched.
- **Classical coding literature** on decoding first-order Reed–Muller or Hadamard codes: not searched (that decodes a known code).
- Full texts of 2604.11729, 0909.4277, 2008.02269, 2212.06996 were not read; comparisons above rest on abstracts.

Note on Zenodo: its robots.txt disallows `/api`. The six targeted API queries above were run, spaced 11 s, as the task brief allowed; flagged so the owner can decide for future passes.
