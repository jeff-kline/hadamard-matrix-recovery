# Claims check 1: approved abstract edits, new credits, records (24 December 2026)

STAGE: CLAIMS CHECK (wording, scope, attribution, records). Proofs were not re-audited.

RESOURCES: I read paper/main.tex (front matter, Part N corollaries, Scope, bibliography), squares.tex, adaptive.tex, README.md, ADMISSION.md, VERIFICATION.md, CORRECTIONS.md, audit/REVIEW.md, audit/P1-SEARCH-LOG.md, audit/approved-prose-2026-12-24.md and all nine reports in audit/reports/. I extracted the text of paper/main.pdf with pdftotext and listed its fonts with pdffonts. I computed the PDF's SHA-256 with shasum. Using shell diff, I compared the abstract with the README and with the approved text. I fetched Kolpakov's two notes at commit 9ad9e0e (raw GitHub) and the commit history of the decoding-radius note (GitHub API). I also fetched the arXiv abstract pages of 2008.02269, 2212.06996 and 0909.4277. No query contained a name, title or constant from this paper. I ran no Python, numerics, build or check scripts.

## Verified without finding

- **Item 2.** The README introduction (lines 7–11) equals the abstract (main.tex lines 59–63) word for word once `$57.5\%$` and `$14.257\%$` are written plainly: diff is empty. The abstract also equals the approved text in audit/approved-prose-2026-12-24.md: diff is empty.
- **(A)** "Earlier polynomial-time guarantees cover a vanishing fraction of erased or flipped entries." This is true of every polynomial-time guarantee the paper cites:
  - [geometric]: $O(n^2/\log n)$ erasures.
  - [kol]: flip rate $c/\log n$, and the derived erasure rate $2c/\log n$.
  - [kolrad]: fewer than $n/2$ of $n^2$ entries.
  - [stuck]: fewer than $n$ erasures, or at most $cn$ for fixed $c\ge1$.
  - [unique] has no algorithm. [dr], [peres] and [lvx] state no recovery guarantee.
  - [ct], [rpca], [cspw], [bandeira] and [abh] cover random codes, low-rank targets or rank-one targets, not a full-rank Hadamard target.
- **kolrad**, checked against the note at 9ad9e0e. The note says: "A deterministic polynomial-time test decides whether an ordinary Hadamard matrix differs from X in fewer than n/2 entries. It recovers the matrix with its original labels and signs. The errors may occur anywhere." It also says: "This radius is sharp for labelled sign squares of even Hadamard order."
  - The "What was known" sentence and the "Arbitrary erasures and uniqueness" sentence (main.tex l.84 and l.210) are accurate.
  - The README sentence is accurate.
  - The GitHub API lists 640bcc4 (2026-12-04T15:10:31Z) as the earliest commit of the file, which matches the bibliography's "first committed 4 December 2026".
- **cspw** (l.216) is exactly citation-audit Fix 1. **dr** (l.213, and the README) matches citation-audit Fix 2 and the audit's reading of Prop. 4.4 and Remark 4.6.
- **Mingo–Speicher** (squares.tex l.41) agrees with the abstract ("optimal upper bound for sums of products of matrix entries … obtained from a graph"). "In terms of operator norms" is the form of their main bound as I recall it; the abstract does not state it.
- **Item 5.** The compiled numbering matches the source order and every number cited outside the paper.
  - Theorems: thm:recovery 1, thm:main 2, thm:risk 3, thm:joint 4, thm:channels 5, mom 6, lower 7.
  - Proposition: prop:diagram 1.
  - Corollaries (flipcor): cor:gauss 1, cor:flip 2, cor:one 3.
  - Lemmas: lines 1, geom 2, clip 3, cov 4, fall 5, op 6, tilt 7.
  - pdftotext confirms each number. The README's "page 3" (Theorems 1–2) and "page 7" (proof guide) are correct.
- **Other records.**
  - The PDF SHA-256 986f237b… equals both VERIFICATION.md and MANIFEST.sha256.
  - All 19 fonts are Type 1.
  - The repository is private (`gh repo view`).
  - No Lean files are tracked on the current branch.
  - The check workflow is dispatch-only. VERIFICATION.md correctly says that its run is not yet recorded.
  - Scripts and logs under verification/ are unchanged since f885d30; only verification/README.md changed.
  - The CORRECTIONS current-revision bullets match the paper: Part F now reads "For $v>0$"; Corollary 3 is cited in adaptive.tex l.46; the cspw and dr text is narrowed; kolrad, schw, monw and ms are cited.

## Findings

### F1. Abstract (C): density range missing (MUST FIX)
- **Location:** main.tex l.63; README l.11 (mirror); audit/approved-prose-2026-12-24.md.
- **Current text:** "For erasures at or above the threshold rate, we also prove lower bounds for scores built from the same entrywise and matrix products, of slowly growing degree, even when their scalar coefficients and a final row and column fit are chosen after seeing the data."
- **Problem:** Theorem 7 requires $(\log n)^{-K}\le p\le p_*$. The sentence sets no upper limit on the erasure rate. It therefore also covers rates such as $1-n^{-1/2}$, where nothing is proved. The Part G audit flagged this exclusion ("densities outside [(log n)^{-K}, p_*]"), and assembly C3 did not carry it over. The sentence also leaves unsaid what is bounded: squared error per cell (assertion 1) and the number of sign errors of direct rounding (assertion 2). One point is an understatement only: the theorem also lets the programs themselves depend on the data. The degree range ("slowly growing") is correct.
- **Replacement:** "For erasures at or above the threshold rate that leave at least a $(\log n)^{-K}$ fraction of entries observed, for any fixed $K$, we also prove lower bounds on the squared error and on the sign errors of direct rounding for scores built from the same entrywise and matrix products, of slowly growing degree, even when their scalar coefficients and a final row and column fit are chosen after seeing the data."
- **Action:** Apply the same text to the README. Because the author approved the current abstract, this change needs the author's approval and an update of the approved-prose record.

### F2. Records claim a citation audit of all references (MUST FIX)
- **Location:** audit/REVIEW.md, release-review table, row "Citations"; ADMISSION.md, A1 bullet "Citation audit".
- **Current text:** REVIEW: "| Citations | All references against their sources | Two overstated attributions, repaired; two not checkable from open text | …". ADMISSION: "**Citation audit** against the sources ([report] (audit/reports/citations.md)). It corrected the descriptions …"
- **Problem:** citations.md audited 32 bibitems ("All 32 entries are cited"). The bibliography now has 36. kolrad, schw, monw and ms were added after the rescan and were not in that audit. This claims a check that did not happen.
- **Replacement, REVIEW row:** "| Citations | The 32 references cited before the prior-work rescan, against their sources | Two overstated attributions, repaired; two not checkable from open text | [citations.md] (reports/citations.md) |". Add the row: "| Claims check | The approved abstract edits, the four references added after the rescan (Kolpakov's decoding-radius note read in full; Schramm–Wein, Montanari–Wein and Mingo–Speicher against their abstracts) and the release records | See report | [claims-check-1.md] (reports/claims-check-1.md) |"
- **Replacement, ADMISSION bullet:** "**Citation audit** of the 32 references cited before the prior-work rescan, against the sources ([report] (audit/reports/citations.md)). It led to corrected descriptions of principal component pursuit and of the projection method of Aragón Artacho, Borwein and Tam. Kline (2019) and the concentration reference were not checkable from open text. The four references added after the rescan were checked in a separate claims check ([report] (audit/reports/claims-check-1.md)): Kolpakov's note in full, the other three against their abstracts."

### F3. Records claim a recheck of every repair (MUST FIX)
- **Location:** audit/REVIEW.md, row "Corollary 3 and the edits of this round"; ADMISSION.md, A1 bullet "Repairs and recheck".
- **Current text:** REVIEW: "| Corollary 3 and the edits of this round | The tensor power argument, its use in Part G, and every repair below | Verified | …". ADMISSION: "A cold check of the corollary and of every repair passed".
- **Problem:** corollary-3.md lists its coverage as follows: Corollary 3, adaptive.tex l.40–54, 79, 112 and 166–168, main.tex l.706–724, and squares.tex l.45, 52, 88, 91 and 98. That covers the Part S, Part F and Part G repairs. It did not check the four Part V wording errata (flips.tex l.79, 120, 206, 254), the citation repairs or the rescan additions; flips.tex was read only at l.1–13.
- **Replacement, REVIEW row:** "| Corollary 3 and the repairs to Parts S, F and G | The tensor power argument, its use in Part G, the Part S clarity errata, the Part F range repair and the Part G wording errata | Verified | [corollary-3.md] (reports/corollary-3.md) |". Add to "Not covered by this round": "The four wording errata in Part V were not rechecked by a separate reader."
- **Replacement, ADMISSION:** "A cold check of the corollary and of the repairs to Parts S, F and G passed ([report] (audit/reports/corollary-3.md)); the four wording errata in Part V were not rechecked."

### F4. Records claim the assembly audit checked every constant (MUST FIX)
- **Location:** ADMISSION.md, A1 first bullet; audit/REVIEW.md, row "Assembly".
- **Current text:** ADMISSION: "An end-to-end assembly audit checked every invocation and constant behind Theorems 1, 2, 3, 5 and 7". REVIEW: "Theorems 1, 2, 3, 5, 7 and Corollary 2 from the parts, every invocation, every constant, and agreement of …"
- **Problem:** assembly.md COVERAGE says "Not covered" for the following:
  - the numerical certificates and the values V, κ, 0.36976366 and M(a);
  - Lemma `clip` (Lemma 3), whose constants 2.4, .64, 4.9 and .8 the auditor "did not re-derive";
  - the internals of Lemma `tilt` (Lemma 7) and of "Two fitted families".

  The report also covered Corollary 1, which the REVIEW row omits.
- **Replacement, ADMISSION:** "An end-to-end assembly audit checked every invocation behind Theorems 1, 2, 3, 5 and 7 and the constants passed between parts; it took the numerical certificates and the internal constants of Lemma 3 from the scripts and component audits. It found one stated range that was narrower than its use, now repaired."
- **Replacement, REVIEW scope cell:** "Theorems 1, 2, 3, 5, 7 and Corollaries 1 and 2 from the parts: every invocation and the constants passed between parts (not the numerical certificates or the internal constants of Lemma 3), and agreement of abstract, introduction, README and scope section"

### F5. VERIFICATION.md: replay claim has no record (MUST FIX unless the coordinator holds a record of that replay; otherwise SHOULD FIX)
- **Location:** VERIFICATION.md, "Build and checks", paragraph 2.
- **Current text:** "It was replayed after the calculations were integrated in commit `f885d30`, and the scripts and logs have not changed since."
- **Problem:**
  - No report or log in the repository records a run of `make check`. The flips logs are timestamped 10:09–10:18 on 24 December, before the f885d30 commit (10:31 −0600). check.sh compares with cmp, so the logs prove only that a run once produced them.
  - The second half of the sentence is verified: `git diff f885d30 -- verification` touches only verification/README.md.
  - The same applies to "two consecutive builds of the candidate produce byte-identical files", which supports ADMISSION R1 ("builds the PDF reproducibly"): no record exists. I did not rebuild, because the brief forbids running scripts and writing other files.
- **Replacement, if no record exists:** "The logs were generated when the calculations were integrated in commit `f885d30`, and the scripts and logs have not changed since. A replay on the candidate commit is pending." Also either record the date and output of the two-build comparison, or change "two consecutive builds of the candidate produce byte-identical files" to "the build is designed to be byte-reproducible with the same TeX installation; a two-build comparison on the candidate will be recorded before the tag."

### F6. Abstract (B): hypothesis named as "fixed depth" (SHOULD FIX)
- **Location:** main.tex l.61; README l.9 (mirror); README l.24.
- **Current text:** l.61: "A graph expansion bounds the Frobenius norm of the bias of a mean-one polynomial score by $O(n^{1/4})$ at any fixed depth." README l.24: "Theorem 6 bounds the Frobenius norm of the bias of a mean-one polynomial score by $O(n^{1/4})$."
- **Problem:** Theorem 6 assumes "All coefficients and program sizes are fixed", with i.i.d. cell vectors having all moments. A fixed depth alone would allow arity, entry degree or coefficients to grow with $n$; the theorem does not cover that. README l.24 drops the qualifier entirely. "Mean-one" is consistent with $m=1$. Separately, "graph expansion" can be read as expansion in the expander sense, while the paper calls the method a square or diagram expansion.
- **Replacement, l.61 and README l.9:** "An expansion into diagrams of squares bounds the Frobenius norm of the bias of any fixed mean-one polynomial score by $O(n^{1/4})$." This needs the author's approval, as in F1.
- **Replacement, README l.24:** "Theorem 6 bounds the Frobenius norm of the bias of any fixed mean-one polynomial score by $O(n^{1/4})$."
- **Optional:** retitle Theorem 6 "Bias of any fixed polynomial program".

### F7. Low-degree comparison: "narrower class" is inaccurate (SHOULD FIX)
- **Location:** main.tex l.219; ADMISSION P1 credit bullet; P1-SEARCH-LOG rescan bullet 2.
- **Current text:**
  - main.tex: "Schramm and Wein~\cite{schw} and Montanari and Wein~\cite{monw} bound the mean squared error of every polynomial of a given degree in planted signal-plus-noise models. Theorem~\ref{lower} concerns a narrower class, scores built from the entrywise and matrix products used here, and a fixed deterministic target."
  - ADMISSION: "… which bound every polynomial of a given degree; Theorem 7 concerns a narrower class and a fixed target;"
  - P1 log: "Theorem 7 is narrower (scores built from the paper's entrywise and matrix products) and concerns a fixed deterministic target; the paper now says so."
- **Problem:**
  - The low-degree bounds apply to polynomials whose coefficients are fixed before the data. Theorem 7 holds simultaneously over data-dependent scalar weights, data-dependent programs and data-dependent readout fits. Its class is narrower in its operations and broader in its adaptivity, so "narrower class" misdescribes it and understates the paper.
  - "Bound" should be "lower-bound". The abstracts say: "lower bound for the best possible mean squared error achievable by any degree-D polynomial" (Schramm–Wein); "no estimator in the (broader) class of constant-degree polynomials can surpass AMP" (Montanari–Wein, rank-one model, random θ).
- **Replacement, main.tex:** "Schramm and Wein~\cite{schw} and Montanari and Wein~\cite{monw} give lower bounds on the mean squared error of every polynomial of a given degree in planted signal-plus-noise models with random signals. Theorem~\ref{lower} differs in three ways: the target is fixed and deterministic, the scores are built only from the entrywise and matrix products used here, and their scalar coefficients and final row and column fit may depend on the data."
- **Replacement, ADMISSION:** "Schramm and Wein, and Montanari and Wein, for low-degree lower bounds in planted models with random signals, which hold for every polynomial of a given degree with coefficients fixed in advance; Theorem 7 has a fixed target and only the paper's two products, but allows data-dependent coefficients;"
- **Replacement, P1 log:** "Theorem 7 differs: it has a fixed deterministic target and only scores built from the paper's entrywise and matrix products, but allows data-dependent coefficients; the paper now says so."

### F8. ADMISSION "Not performed" list is incomplete and partly overbroad (SHOULD FIX)
- **Location:** ADMISSION.md, P1, "Not performed".
- **Current text:** five bullets, including "full texts of the closest works beyond their abstracts".
- **Problem:**
  - The list omits three items that the log records as not performed: Hexagon search and `/api/query`; the classical literature on decoding first-order Reed–Muller and Hadamard codes; and GitLab, Codeberg, OSF and Figshare.
  - The full-text bullet is broader than the log. The log names four works (2604.11729, 0909.4277, 2008.02269, 2212.06996). The audits did read other close works in full, such as 2612.04791, the Kolpakov notes and He et al.
  - The "It searched" list also omits the 13 web searches (W1–W13). That omission understates only.
- **Replacement, full-text bullet:** "full texts of 2604.11729, 0909.4277, 2008.02269 and 2212.06996; the comparisons with them rest on their abstracts;"
- **Additional bullets:** "- Hexagon search and its query API (disallowed);" "- the classical literature on decoding first-order Reed–Muller or Hadamard codes, which decodes a known code;"
- **Replacement, last bullet:** "Google Scholar, MathSciNet, IEEE Xplore, GitLab, Codeberg, OSF and Figshare."
- **Addition to "It searched":** "- 13 general web searches;"

### F9. REVIEW "fresh context" conflicts with the reports (SHOULD FIX)
- **Location:** audit/REVIEW.md, release review, paragraph 1.
- **Current text:** "Before the release candidate, separate AI auditors read each part of the integrated manuscript in a fresh context."
- **Problem:**
  - Both Part S reports record EXPOSURE: their context held the owner's memory index, which mentioned favourable earlier reads ("read, no gap", "P1 for V/S clean").
  - Parts T and C were not read again in this round (Dispositions, "Not covered").
- **Replacement:** "Before the release candidate, separate AI auditors read the parts of the integrated manuscript listed below, each in a separate context. The two Part S auditors report that their context included the owner's memory index, which mentioned favourable earlier reads; both say they disregarded it. Parts T and C were not read again in this round."
- **Optional, README l.71:** change "read each part of the integrated paper and its assembly" to "read the parts of the integrated paper listed in the review record, and its assembly".

### F10. REVIEW disposition of the Part G errata is incomplete (SHOULD FIX)
- **Location:** audit/REVIEW.md, Dispositions, "Parts V and G".
- **Current text:** "wording errata were applied (four in V, four in G). None changes a statement."
- **Problem:** part-g.md lists seven errata. Four (1, 2, 3, 5) are visible in adaptive.tex. The record does not dispose of the other three: erratum 4 (the weight wording in Lemma 6), erratum 6 (notation overloads) and erratum 7 ($C_0=8$, superseded by Corollary 3). Part V's optional O(n^{-6}) remark is also undisposed.
- **Replacement:** "Wording errata were applied: all four in V, and errata 1, 2, 3 and 5 of seven in G. In G, erratum 7 is superseded by Corollary 3; errata 4 and 6 (weight wording in Lemma 6, notation overloads) were not applied. None changes a statement."
- **Action:** confirm against adaptive.tex before adopting this wording.

### F11. Credit paragraph heading names erasures only (OPTIONAL)
- **Location:** main.tex l.209, the paragraph heading over the kolrad sentence.
- **Current text:** "\paragraph{Arbitrary erasures and uniqueness.}"
- **Problem:** the paragraph now also credits a decoder for arbitrary sign errors.
- **Replacement:** "\paragraph{Arbitrary errors and uniqueness.}"

### F12. README: how the decoding-radius note was found (OPTIONAL)
- **Location:** README l.57.
- **Problem:** the README says how the cubic note was found but not how the decoding-radius note was found. The P1 log and ADMISSION do say it; the project's credit rule is to say where and how.
- **Replacement:** after "…that radius is sharp for labelled matrices." add: "We found this note in the same way, during the prior-work rescan."

### F13. P1 log: description of the Parseval note (OPTIONAL)
- **Location:** P1-SEARCH-LOG rescan, bullet 1, last sentence.
- **Current text:** "`parseval_sign_repair.md`, treats errors confined to a few rows."
- **Problem:** priority.md describes its condition as at most $s$ errors in each of $a$ rows with $2as<n$, which allows up to about $n/2$ rows.
- **Replacement:** "`parseval_sign_repair.md`, treats errors in $a$ rows with at most $s$ per row, $2as<n$."

MUST FIX count: 4 (F1–F4; F5 becomes a fifth if no record of the f885d30 replay exists)

---

Coordinator note, 24 December 2026: in the quoted record text of findings F2 and F3, a space was inserted between `]` and `(` in 7 places, so that the repository link check does not read the quoted links as links from this folder. Trailing spaces were removed. No other change.
