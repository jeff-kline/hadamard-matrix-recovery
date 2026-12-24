# Literature comparison and search limits

**Scope note, 24 December 2026.** The [rescan](#rescan-for-parts-v-s-and-g-24-december-2026) below covers the current claims, including the unrestricted flip decoder (Part V), the square expansion (Part S) and the adaptive erasure bounds (Part G). The sections after it are the historical record of the earlier searches; the current Parts S, V and G supersede the symmetry-based draft they discuss, and their numbering refers to the version searched.

## Rescan for Parts V, S and G, 24 December 2026

Searches ran on 24 December 2026, about 18:30 to 18:55 UTC. Queries carried no author name, title, percentage or threshold; one web query (W5) included the exponent $n^{1/4}$.

**Result.** For each of the five claims (erasure recovery at a constant fraction, the flip decoder at an unknown constant rate, optimality within the two fixed classes, Part G and Part S) we found no earlier result in the material searched. This is not a priority guarantee; the searches not performed are listed below.

**Added to the paper after the rescan.**
- A proof note in Kolpakov's public repository (`theory/proofs/hadamard_decoding_radius.md`, first committed 4 December 2026, commit `640bcc4`) gives a deterministic polynomial-time decoder for fewer than $n/2$ sign errors in arbitrary positions and shows the radius is sharp for labelled matrices. It corrects a vanishing fraction of entries; the paper's decoders correct a constant fraction of random errors. We found it by a keyword search of a local copy of the repository downloaded for an earlier review. It is now cited in the introduction and in *Relation to earlier work*. A related note in the same folder, `parseval_sign_repair.md`, treats errors in $a$ rows with at most $s$ per row, $2as<n$.
- Schramm and Wein (arXiv:2008.02269) and Montanari and Wein (arXiv:2212.06996) give lower bounds on the mean squared error of every polynomial of a given degree in planted models with random signals. Theorem 7 differs: it has a fixed deterministic target and only scores built from the paper's entrywise and matrix products, but allows data-dependent coefficients; the paper now says so.
- Mingo and Speicher (arXiv:0909.4277) give sharp operator-norm bounds for graph-indexed sums of products of matrix entries. The paper now cites them beside Proposition 1, which uses the Hadamard orthogonality identities. The comparison rests on the abstract and on the definition of the norm in the introduction (arXiv HTML of v1).

Closest cited works, unchanged: Kline (2019), Kolpakov's cubic decoder, Hexagon 2612.04791 (arbitrary erasures), the counting release, Gorini, Jones, Kunisky and Pesenti (2604.11729), Jones and Pesenti (2404.07881), Celentano, Montanari and Wu, Dudeja, Liu and Ma, and Semerjian (2402.16719). Sohn and Wein (doi:10.1145/3717823.3718294) and arXiv:2610.28971 were screened and not added.

| Venue | Query | Hits screened | Relevant |
|---|---|---|---|
| Hexagon `/rss/all` | feed (50 items, 16:08–18:23 GMT) | 50 titles, keyword filter | none |
| Hexagon `/list/2612?page=1..30` | all pages | 7098 records, title filter; 111 matched the broad filter; 252 ids are above 2612.07004, the last log's cutoff | only known works or the author's (2612.04791, 04862, 07239, 07240) |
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
| Web search W1 | exact recovery Hadamard matrix from random sign flips polynomial time algorithm 2026 | 10 links | the author's counting release only |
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
| Zenodo API | Hadamard AND recovery (53 total, 25 newest screened) | 25 | none beyond the author's works and 2612.04791 |
| Zenodo API | Hadamard AND flips (10) | 10 | none |
| Zenodo API | Hadamard AND erasures (2) | 2 | none (2612.04791, cited) |
| Zenodo API | Hadamard AND completion (37) | 25 | none beyond the author's works and 2612.04791 |
| Zenodo API | Hadamard AND denoising (4) | 4 | none |
| Zenodo API | low-degree AND matrix completion AND lower bound (30) | 25 | none |
| OpenAlex citers | 2604.11729 | 6 of 6, by title | none; 2610.28971 and 2610.05327 are AMP universality |
| OpenAlex citers | 2404.07881 | 11 of 11, by title | 2604.11729 (cited), 2512.07816, 10.1145/3717823.3718294 |
| OpenAlex citers | 2611.29179 | 0 | none |
| Semantic Scholar citers | 2611.29179 | empty list returned | none |
| Local copies of repositories downloaded for earlier reviews | regex for flip/erasure/decoding/recovery, pinned diagram, semi-random, low-degree completion | matching files spot-checked, plus the butson_towers notes | the decoder notes under section 3 |

**Searches not performed.**
- arXiv keyword search and API (`arxiv.org/search`, `export.arxiv.org/api`): disallowed by robots.txt. Coverage is the December listings and web search.
- arXiv listings for cs.LG, math.ST, math.OC, eess.SP and cs.CC, and listings before December. cs.LG and math.ST are the likeliest places for an overlap with Part G or the fixed-class results.
- Semantic Scholar citers of 2604.11729 and 2404.07881: HTTP 429 on every attempt. OpenAlex was used instead; its citation coverage is incomplete.
- Hexagon search and `/api/query` (disallowed); Hexagon months before December were not listed again.
- Google Scholar, MathSciNet, IEEE Xplore, GitLab, Codeberg, OSF and Figshare.
- The classical literature on decoding first-order Reed–Muller or Hadamard codes, which decodes a known code.
- Full texts of 2604.11729, 2008.02269 and 2212.06996, and of 0909.4277 beyond the definition of the norm in its introduction (arXiv HTML of v1); the comparisons rest on the abstracts and that definition.

Zenodo's robots.txt disallows `/api` for crawlers; the six targeted queries above used its documented client API, one query per search, spaced 11 seconds apart.

## Earlier searches

23 December 2026 US Central time, closing searches on 24 December UTC.

The first sections concern the erasure results and the fixed-estimator limits of Theorem 3. The comparison for noisy observations in them is preliminary. The section [Convex decoding and the symmetry extension](#convex-decoding-and-the-symmetry-extension) records a separate search for Parts V and S on 24 December UTC.

We looked for two results. Does an algorithm recover every preselected labelled sign Hadamard matrix in polynomial time with high probability at a fixed random observation density below one? Are the optimal limiting risks already characterized for the two classes of fixed estimators in Theorem 3? We found neither result in the material screened. Indexing delays, incomplete coverage and the difficulty of finding results embedded in other work limit this finding. We make no assertion of priority.

## Random erasures

[Kline (2019), Section 2.2](https://doi.org/10.1016/j.tcs.2019.01.025) studies inversion after $O(n^2/\log n)$ random deletions. The paper cites that scale only. For example, a uniform deletion set can erase a whole row when the number of deletions is at least $n$, leaving the displayed inverse undefined. This event might be rare and does not refute a high-probability version. The argument here uses no inversion guarantee from that paper.

We found [Kolpakov's cubic score](https://github.com/sashakolpakov/butson_towers/blob/9ad9e0eeefec5fe48694106ed279ad5c1dbf553b/theory/proofs/cubic_sign_decoder.md) by searching a local collection of public repositories for recovery and erasure terms. The proof is inside the Butson Towers repository. The local file matched the public file at the linked revision of 6 December 2026 UTC. The note treats independent unmarked flips and gives a uniform guarantee at flip rate at most $c/\log n$ for sufficiently small $c$. The polynomial is $(2n-1)X-XX^\top X$. Testing the Gram matrix checks membership alone.

The following reduction is ours. Filling independent erasures at rate $r$ with independent fair signs gives independent flips at rate $r/2$. This also handles a uniform set of at most $cn^2/\log n$ holes. Draw a binomial count with mean $2cn^2/\log n$ and enlarge the erased set uniformly to this size. If the count is too small, declare failure. Its lower tail tends to zero, and conditional on a feasible count, the enlarged set is uniform. This yields the previous erasure scale without relying on the inversion result. The present proof must first get from a majority of missing entries to an accurate estimate.

## Other guarantees and methods

- [Hadamard matrices and the art of getting stuck](https://hexagonmath.org/pdf/2612.04791v1#page=24) gives unique decoding below $n$ arbitrary erasures. Theorem 5.5 and [Proposition 5.6](https://hexagonmath.org/pdf/2612.04791v1#page=27) give bounds and deterministic listing in time $2^{20c^2}n^{O(1)}$ for at most $cn$ erasures, $c\ge1$. The list may have multiple members.
- [Kline's counting result](https://doi.org/10.5281/zenodo.25452098) gives uniqueness from $O(n^2/\log n)$ random observations. The running time question at that scale remains open here. We compared the local release and [Hexagon record](https://hexagonmath.org/2612.04862v1).
- [Aragón Artacho, Borwein and Tam](https://doi.org/10.1017/S1446181114000145) use orthogonality and sign projections. [Peres et al.](https://arxiv.org/abs/2201.13157) study equivariant networks experimentally. Our lower bound uses the precise gates, growth conditions and sign regularity in Parts B and L. We make no claim that it covers every trained network.
- [Ma and Ping](https://arxiv.org/abs/1602.06509) and [He et al.](https://arxiv.org/abs/2611.29179) provide precedents for removing an incoming error component and alternating denoisers. [Troiani et al.](https://proceedings.mlr.press/v190/troiani22a.html) supply the Gaussian spectral comparison in Part F. [Ó Catháin and Wanless](https://arxiv.org/abs/1502.02353v1) give the distance bound used in validation. The proof derives both calculations in its own conventions.
- The discussion on page 5 also credits results on optimality with memory, spectral functions, universality and diagram expansions. The distinction here is the analysis of products of evolving matrices depending on the same random mask for each deterministic target.

## Additional comparisons for the expanded manuscript

We checked [Lv and Xiao, Section 5.4](https://arxiv.org/pdf/2610.14416#page=19), where the reported success criterion for the Hadamard experiment tests proximity to orthogonality. Recovering a specified target is a different success event. [He et al., Conjecture 1](https://arxiv.org/pdf/2611.29179#page=3) state the Gaussian equivalence behind their state evolution as a conjecture in that paper.

[Roozbehani and Polyanskiy, Lemma 2](https://arxiv.org/pdf/1911.12263#page=16) identify the erasure and binary symmetric extremes in the less-noisy order at fixed $\chi^2$-capacity. See also [Gu and Polyanskiy, Lemma 21](https://proceedings.mlr.press/v195/gu23b/gu23b.pdf#page=26). We use the scalar posterior-variance comparison and make no priority claim for the ordering of the channels themselves. The question in Part N is how the comparison transfers to the infima over the two classes of matrix estimators. The cubic example starts from Kolpakov's score.

The added search was preliminary. We paired “Hadamard matrices” with “sign flips”, “binary symmetric channel”, “noisy matrix”, “denoising”, “cubic” and “Gaussian noise”, and searched for extremal binary memoryless symmetric channels at fixed squared reliability. Results included known-transform coding problems and rotationally invariant priors. We have not conducted a full priority search on the new risk formulas, thresholds or flip example. The earlier search counts below concern the original erasure results.

## Convex decoding and the symmetry extension

Searches ran between 05:00 and 05:26 UTC on 24 December 2026. We asked two questions. Does an efficient algorithm with a proof recover every preselected labelled Hadamard matrix exactly from a fixed fraction of random sign flips at unknown positions? Is exact recovery of Sylvester or Paley matrices in an unknown signed labelling already known at higher fixed flip rates? We found neither result in the material screened. The limits stated above apply, and we make no assertion of priority. This search did not cover the risk formulas or thresholds of Theorem 3.

The closest work we found:

- Convex decoding of a constant fraction of errors. [Candès and Tao](https://doi.org/10.1109/TIT.2005.858979) decode codewords of random real codes by linear programming. Principal component pursuit removes corrupted entries from low-rank matrices: [Candès, Li, Ma and Wright](https://doi.org/10.1145/1970392.1970395), [Chandrasekaran, Sanghavi, Parrilo and Willsky](https://doi.org/10.1137/090761793), and for dense errors [Ganesh, Wright, Li, Candès and Ma](https://doi.org/10.1109/ISIT.2010.5513538). The target in Part V has full rank, and its constraint set uses only properties shared by every Hadamard matrix.
- Exact recovery of rank-one sign matrices by semidefinite programs, in community detection and $\mathbb Z_2$ synchronization: [Abbe, Bandeira and Hall](https://doi.org/10.1109/TIT.2015.2490670) and [Bandeira](https://doi.org/10.1007/s10208-016-9341-9). [Ling](https://doi.org/10.1016/j.acha.2022.02.003) treats orthogonal and permutation group synchronization by spectral methods. These targets are rank one or have low rank.
- Box relaxations for sign vectors. [Thrampoulidis, Xu and Hassibi](https://doi.org/10.1109/TSP.2018.2831622) bound symbol error rates under Gaussian sensing. They do not consider exact recovery of a structured matrix.
- Splitting one observation. [Leiner, Duan, Wasserman and Ramdas, Proposition 10](https://arxiv.org/pdf/2112.11079v9) release a randomly flipped copy of a Bernoulli observation and then the observation itself. [Neufeld, Dharamshi, Gao and Witten, Remark 5](https://arxiv.org/pdf/2301.07276v3) state that their thinning does not apply to Bernoulli observations. We read both in full. Wang and Wang, [arXiv:2612.01092](https://arxiv.org/abs/2612.01092), apply Bernoulli fission to binary networks; we read the abstract only. The split in Part S is different, and the paper cites the first two works where it introduces the split.
- Kolpakov's [Butson Towers](https://github.com/sashakolpakov/butson_towers) repository has no commits after `1ce1912` of 10 December 2026. The proof notes added after `9ad9e0e` concern constructions and counting. The cubic score credited above corrects flips at probability $c/\log n$. Kolpakov's Hexagon works dated after 10 December concern matrix multiplication and lattices.
- Mausberg's [arithmetic reconstruction](https://github.com/SamMausberg/arithmetic-reconstruction) repository, at its single commit `49ec5aa` of 15 December 2026, contains no theorem on recovery from sign errors. Hadamard matrices appear only in a rigidity citation, Hadamard's inequality and a unitary model.
- The [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) claim queue and Kolpakov's fork of it, cloned at its 13 December state: Hadamard items concern existence and constructions. Issue and pull request searches pairing Hadamard with recovery, decoding, flips, noise, erasures or denoising returned nothing.
- Permutation decoding of generalized Hadamard codes, for example [arXiv:2612.39094](https://arxiv.org/abs/2612.39094), decodes a known code. We did not search the classical literature on decoding first-order Reed–Muller codes.

Sources screened:

| Source | Coverage |
|---|---|
| Hexagon | 6,798 titles of December 2026 through 2612.07004 at 05:08 UTC, filtered by recovery, decoding, noise, symmetry and splitting terms; about 110 matching titles read. The feed was read from 03:08 to 05:08 UTC. Works between 00:58 and 03:08 UTC were covered by the monthly title list only. |
| arXiv | All 42 titles containing Hadamard submitted from 15 November to 23 December 2026. Four keyword queries pairing Hadamard with flips, noise, corruption, denoising, recovery and decoding, sign flips with exact recovery, and Paley with recovery returned 25 records, none relevant. Other keyword queries in this pass were refused for rate limits. |
| OpenAlex and web | Twelve OpenAlex lookups to verify records. Eight web searches covering corrupted Hadamard entries, $\mathbb Z_2$ synchronization, unknown permutations, orbit averaging and data splitting, about 80 links screened by title. |
| GitHub | 29 repository queries and one listing of recently updated Hadamard repositories; about 25 code queries; Lean code queries for Hadamard decoding. No repository is devoted to recovering a Hadamard matrix from errors. |
| Zenodo | Nine queries sorted by date, pairing Hadamard with decoding, flips, denoising, noisy recovery, error correction, convex recovery, corruption and Paley decoding. |

Not performed: aiXiv did not resolve in this pass, so its coverage ends at the earlier search. Semantic Scholar refused requests. MathSciNet, Google Scholar, IEEE Xplore, GitLab, Codeberg, OSF and Figshare were not searched. December arXiv category listings were not browsed. Several neighbouring works were read only as abstracts or metadata: Ganesh et al., Abbe et al., Bandeira, Ling, Thrampoulidis et al. and Wang and Wang. GitHub code search is sparse, so its empty results do not establish absence.

## Search record

The [search tables](search-tables.zip) contain the following five tab-separated snapshots. Counts refer to distinct records within each table. They count discovery results, not full papers read.

| Table | Coverage |
|---|---|
| closing-titles | 8,739 [Hexagon](https://hexagonmath.org/list) titles reconciled against the [sitemap](https://hexagonmath.org/sitemap.xml) by identifier and version. The latest [feed](https://hexagonmath.org/rss/all) publication in the snapshot was 00:58:51 UTC on 24 December. |
| forward | 66 OpenAlex citing records including XPAC for Kline (2019), Peres et al., Aragón Artacho et al. and the earlier counting release. |
| algorithm-citers | 51 OpenAlex citing records including XPAC for arXiv 2203.07752, 2404.07881, 2506.23010, 2604.11729 and 2611.29179. |
| recent | 273 OpenAlex title hits since 2025 for “Hadamard matrix” and “Hadamard matrices”. |
| ai-all | 241 aiXiv results across the Hadamard, completion, recovery, erasure, denoising, Gaussian equivalence, masked matrix and approximate message passing searches, at most 100 per query. |

The Hexagon scan found 53 titles mentioning Hadamard. The wider screen included sign reconstruction, completion, missing entries, sampling, spectral denoising and state evolution. We inspected 30 direct records and searched nine nearby full texts. No result about a different observable was counted as an exact decoder.

OpenAlex ranked searches used the first 60 results per query for “Hadamard matrix recovery”, “Hadamard matrix erasures”, “Hadamard matrix completion” and “Hadamard recovery from random entries”. A Zenodo title query combined Hadamard with recovery, completion, erasures or reconstruction and returned 20 records. GitHub repository and code searches used the older titles and combinations of Hadamard with completion, missing entries, erasure, recovery and reconstruction. Even targeted repository searches missed the cubic note. Direct retrieval confirmed it. Additional checks covered arXiv listings and full-text queries, references in close papers and general web searches. Some sources were accessible only as abstracts or excerpts. In particular, full texts of the Goldberger–Strassler paper and Dhanaraju thesis were unavailable in this pass.

We search for and credit papers and preprints (journals, arXiv, Hexagon, aiXiv), and repositories or archives devoted to a result that the searches we log can find. When we find an earlier result anywhere else, such as a note inside a larger repository, we credit it, say where it appears and how we found it. We do not undertake to search for such results, and our novelty statements do not cover them.
