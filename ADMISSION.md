# Release record

**Current verdict: ADMITTED.** Version 1.0.0, 25 December 2026 (Chicago). Jeffery Kline. Admission is a release decision, not peer review or a certificate of correctness. Independent human expert review remains outstanding.

25 December 2026. This is the record for version 1.0.0 of *Polynomial-time recovery of Hadamard matrices from random erasures and sign flips*. On 24 December 2026 the author approved the abstract, which is also the README introduction, with three edits the author chose; after the first claims check the author approved revised wording for two of its sentences, and after the second a further revision of one of them, the same day ([approved text](audit/approved-prose-2026-12-24.md)). On 25 December 2026 the author decided to include the Lean formalization in this version: "let's fold lean work in current state into initial release". The same day the author approved the text that describes it: the abstract sentence, the *What is new* paragraph, the README section *Formal verification* and the paper section of the same name; the `VERIFICATION.md` paragraph and `lean/README.md` were not part of the question ([approved text](audit/approved-prose-2026-12-24.md)). Later that day the author approved the paper's introduction and its sections through *Guide to the proof*, rewritten for readability at the author's request ([approved text](audit/approved-prose-2026-12-24.md)).

| Gate | Result | Evidence |
| --- | --- | --- |
| P1 · Prior work and attribution | PARTIAL (searches not performed are listed below) | See below. |
| A1 · Claims and verification | PASS | See below. |
| R1 · Reproduction and archive | PASS | `make paper` builds the PDF reproducibly with the same TeX installation ([record](audit/build-reproducibility.md)); `make check` replays the finite calculations, and a GitHub Actions run replayed them on the candidate ([record](VERIFICATION.md)); `make lean` builds the Lean formalization, and a CI run on the Lean sources of this version produced the pinned axiom report ([record](VERIFICATION.md#lean)); `MANIFEST.sha256` lists the tracked files. [Verification](VERIFICATION.md) The Zenodo archive rebuilds the tagged PDF exactly. Tag, archive and DOI: see Publication below. |

Hexagon deposit: [hexagon:2612.07930v1](https://hexagonmath.org/abs/2612.07930), 25 December 2026, CC BY 4.0, subject math.CO with cross-lists math.PR and cs.DS. Hexagon compiled it from the four uploaded `.tex` files, which are identical to those in `paper/` from this commit on. They add to the source at commit `f4326a9` the title-page line "First public release and DOI: 25 December 2026 (UTC)" and the section "Release history", which record when the work first became public; the mathematics is unchanged. Hexagon's source download is byte-identical to the upload, and its text is identical to the living PDF apart from Hexagon's identifier stamp.

**P1.** A logged rescan on 24 December 2026 ([log](audit/P1-SEARCH-LOG.md), [report](audit/reports/priority.md)) covered the five principal claims: erasure recovery at a constant fraction, the flip decoder at an unknown constant rate, optimality within the two fixed classes, the adaptive bounds of Part G and the square expansion of Part S. It searched:
- GitHub repositories and code, and the issue trackers of two collections of solved problems;
- Zenodo;
- the December 2026 arXiv listings in math.CO, cs.IT, math.PR, cs.DS and stat.ML;
- the Hexagon listings for December 2026 and its feed, and aiXiv;
- the works citing Gorini, Jones, Kunisky and Pesenti, Jones and Pesenti, and He et al., screened by title;
- 13 general web searches;
- local copies of repositories downloaded for earlier reviews.

It found no earlier result for any of the five claims. The paper credits:
- Kline (2019) for recovery from $O(n^2/\log n)$ random erasures by inversion;
- Kolpakov for the cubic score that corrects independent flips at rate $c/\log n$, and for a deterministic decoder of fewer than $n/2$ arbitrary sign errors; both are proof notes in his public repository, the second found during the rescan by a keyword search of a local copy of the repository;
- the authors of Hexagon 2612.04791 for unique decoding and listing with at most a linear number of arbitrary erasures;
- He et al. for the Gaussian state-evolution conjecture, and Troiani et al. for the spectral error formula;
- Schramm and Wein, and Montanari and Wein, for low-degree lower bounds in planted models with random signals, which hold for every polynomial of a given degree with coefficients fixed in advance; Theorem 7 has a fixed target and only the paper's two products, but allows data-dependent coefficients;
- Mingo and Speicher for graph-sum bounds for general matrices.

Not performed:
- the arXiv search page and export API, which robots.txt disallows;
- the arXiv listings in cs.LG, math.ST, math.OC, eess.SP and cs.CC, and listings before December;
- the Semantic Scholar citers of two anchors (rate-limited; OpenAlex was used);
- Hexagon search and its query API (disallowed);
- the classical literature on decoding first-order Reed–Muller or Hadamard codes, which decodes a known code;
- for the prior-work comparison, full texts of 2604.11729, 2008.02269 and 2212.06996, and of 0909.4277 beyond the definition of the norm in its introduction; those comparisons rest on the abstracts and that definition (the citation audit separately checked the paper's citation of 2604.11729 against its v1);
- Google Scholar, MathSciNet, IEEE Xplore, GitLab, Codeberg, OSF and Figshare.

The Zenodo record API was queried, although robots.txt disallows `/api` for crawlers; it is Zenodo's documented client API.

**A1.**
- **Process-separated reviews of the integrated paper** ([review record](audit/REVIEW.md)). Part S had a failure search from the statement alone, then a proof audit; both passed. Separate proof audits of the limit formulas (Parts B, F and N), of Part V with its link to the formal law, and of Part G all passed. An end-to-end assembly audit checked every invocation behind Theorems 1, 2, 3, 5 and 7 and the constants passed between parts; it took the numerical certificates and the internal constants of Lemma 3 from the scripts and component audits. It found one stated range that was narrower than its use, now repaired.
- **Repairs and recheck.** Corollary 3 (the tensor power trick) now supplies the constant one that Part G uses. A cold check of the corollary and of the repairs to Parts S, F and G passed ([report](audit/reports/corollary-3.md)); the four wording errata in Part V were rechecked in the second claims check ([report](audit/reports/claims-check-2.md)). The dispositions are listed in the review record.
- **Citation audit** of the 32 references cited before the prior-work rescan, against the sources ([report](audit/reports/citations.md)). It led to corrected descriptions of principal component pursuit and of the projection method of Aragón Artacho, Borwein and Tam. Kline (2019) and the concentration reference were not checkable from open text. The four references added after the rescan were checked in a separate claims check ([report](audit/reports/claims-check-1.md)): Kolpakov's note in full, the other three against their abstracts.
- **Claims check** of the approved abstract edits, the new references and the release records ([report](audit/reports/claims-check-1.md)). It found four records that overstated what a review covered, now corrected, and two abstract sentences, revised with the author's approval.
- **Second claims check** of the revised sentences, the Part V errata and the revised records ([report](audit/reports/claims-check-2.md)). It found one abstract sentence broader than Theorem 6, revised with the author's approval, and nine record issues (two unsupported statements and seven wording or count corrections), all corrected or disposed in the review record.
- **Third claims check** of the revised sentence, the README introduction and its sentence on Theorem 6, Part G erratum 8 and the records revised after the second check ([report](audit/reports/claims-check-3.md)). It found the revised sentence accurate, confirmed that both algorithms' polynomial steps lie in the class of Theorem 6, and found no error in the paper. It found three record errors (a misattributed erratum, a miscount of the second check's findings, and records that disagreed about the Mingo–Speicher reading) and made two optional record suggestions. All five were applied, together with a one-sentence clarification in Part S. Its optional README suggestion was not applied.
- **Fourth claims check** of the text added after the third check and of the whole record for statements that had become false ([report](audit/reports/claims-check-4.md)). It found no error in the paper and no false claim in the abstract. Its seven record and wording corrections, including a sharper form of the Part S clarification, and its three optional suggestions were applied.
- **Fifth claims check** of the record sentences added after the fourth check, on the public repository and the verification run ([report](audit/reports/claims-check-5.md)). It found every claim supported; its optional wording suggestion was applied.
- **Lean formalization.** The formalization in `lean/` compiles in CI with no `sorry`, and the axiom report for its 95 audited theorems lists only `propext`, `Classical.choice` and `Quot.sound` ([record](VERIFICATION.md#lean)). Three process-separated AI audits compared the formal statements with the paper ([report 1](audit/lean-fidelity.md), [report 2](audit/lean-fidelity-tails.md), [report 3](audit/lean-fidelity-theorem6.md)). Cold checks compared every sentence that describes the formalization with the Lean source ([Lean prose check](audit/lean-prose-check.md)).
- **Sixth claims check** of the records of the author's decision to include the formalization and of the approval of its text ([report](audit/reports/claims-check-6.md)). It found five wording defects, among them an overstated check history and a wrong time of day, all corrected; a recheck found the corrections accurate.
- **Readability edit.** At the author's request the forced page breaks were removed, and the introduction and the five sections through *Guide to the proof* were rewritten for readability; the abstract and the statements of Theorems 1–3 did not change. The seventh and eighth claims checks compared the rewritten text with the audited text sentence by sentence ([report 7](audit/reports/claims-check-7.md), [report 8](audit/reports/claims-check-8.md)). They found no dropped claim and no changed credit or number, and the four new framing sentences that needed fixing were fixed and their two optional suggestions applied. The author approved the rewritten text ([approved text](audit/approved-prose-2026-12-24.md)).
- **Earlier examination.** The original erasure theorems had a two-stage examination, archived in [examination.zip](audit/examination.zip).
- **Fonts.** Every font in the PDF is Type 1.

**Obstacle and reach.**
- **Obstacle: CITED.** Iterating spectral and entrywise steps on the same observations needs a Gaussian law for the reused scores that holds for every fixed Hadamard matrix. Gorini, Jones, Kunisky and Pesenti (arXiv:2604.11729) describe particular transforms, including variants of the Walsh–Hadamard matrices, as "the first non-trivial deterministic matrices" for which they compute the traffic distribution. He et al. (arXiv:2611.29179, Conjecture 1) state Gaussian state evolution for alternating denoising as a conjecture for rotationally invariant random signals.
- **Reach: CHECKED.** Corollary 2 analyzes Kolpakov's cubic score at every fixed flip rate, uniformly over the target, and gives its limiting error fraction. Proposition 1 with Corollary 3 is a statement about every real Hadamard matrix, which Part G uses outside the recovery theorems.

**Scope.** Theorems 1–7, Proposition 1 and Corollaries 1–3, with the supporting parts T, C, R, B, F, D, L, A, N, S, V and G. The optimal polynomial-time rates are open (Scope and open problems).

**Repository.** The repository is jeff-kline/hadamard-matrix-recovery on GitHub and has been public since 24 December 2026. Before it was made public it was recreated with a fresh history that begins with this release candidate; the earlier private development history was not carried over. The Lean formalization was developed on its `lean` branch and entered the default branch in commit `e20be39`, one squashed commit of the branch tip `0da0c02`. The archive route is Zenodo's GitHub integration. The author controls visibility, push, tag, release, DOI and the site entry.

**Publication.**
- GitHub published v1.0.0 on 25 December 2026. The annotated tag `v1.0.0` (tag object 881797e, tagger the author's GitHub noreply identity) points to commit 5476a7a23459f98ac90ad10c80913ca589954f8e. [Release](https://github.com/jeff-kline/hadamard-matrix-recovery/releases/tag/v1.0.0)
- Zenodo record 25633195, published 25 December 2026: version DOI [10.5281/zenodo.25633195](https://doi.org/10.5281/zenodo.25633195), all versions [10.5281/zenodo.25633194](https://doi.org/10.5281/zenodo.25633194). Title, creator, version v1.0.0, license GPL-3.0, resource type and the link to the tagged repository match; the DOI resolves.
- The Zenodo file `jeff-kline/hadamard-matrix-recovery-v1.0.0.zip` (1448291 bytes, MD5 73f59e46086493744a3bb41e403978ae, SHA-256 dd8a734fd351a0bcf338dcaa0d0e2d3b141678299065ccd41bb6d320e516fb59) is byte-identical to the GitHub `zipball/v1.0.0` downloaded twice and pinned before the release. As a secondary check, `git archive v1.0.0` (zip, 1444755 bytes) gave identical bytes twice; it is not expected to equal the provider zipball.
- `make paper` on the extracted Zenodo archive reproduces the tagged PDF (SHA-256 89de5d96d639382563db702153ccae2ff8ee8b82a8367e46e8eb10c3845aff14), and every hash in its `MANIFEST.sha256` verifies.
- Site entry: [jeff-kline.github.io](https://jeff-kline.github.io/#project-hadamard-matrix-recovery), commit d4f3f1b, deployed and read back on 25 December 2026, with the repository link and the version DOI.

This record follows the [research program standard](https://jeff-kline.github.io/posts/research-program/index.html). Admission is a release decision. It is not peer review and not a certificate of correctness.
