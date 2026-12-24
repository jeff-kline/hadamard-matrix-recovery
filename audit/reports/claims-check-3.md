# Claims check 3

Date: 24 December 2026.

STAGE: claims check (wording, hypotheses, records). Read-only. I did not edit any file except this report, and I did not run builds, scripts, Python, numerics or network access.

SCOPE: (1) abstract sentence B against Theorem 6, including whether the spectral and entrywise steps of both algorithms lie in Theorem 6's class; (2) the first sentence of README l.24 against Theorem 6; (3) the README introduction against the abstract; (4) `paper/adaptive.tex` l.82, Part G erratum 8; (5) the records changed after `audit/reports/claims-check-2.md`: `ADMISSION.md`, `audit/REVIEW.md`, `VERIFICATION.md`, `audit/build-reproducibility.md`, the Schramm–Wein/Montanari–Wein bullet of `audit/P1-SEARCH-LOG.md`, and the third entry of `audit/approved-prose-2026-12-24.md`.

FILES READ: `paper/main.tex` l.58–217 and l.540–679 (Part R, end of Section 3 through Part A, and Part B Sections 1–5); `paper/squares.tex` in full; `paper/flips.tex` l.1–140 and l.213–245, plus grep over the rest; `paper/adaptive.tex` l.1–120; `README.md` l.1–40; `ADMISSION.md`, `audit/REVIEW.md`, `VERIFICATION.md`, `audit/build-reproducibility.md`, `audit/approved-prose-2026-12-24.md` and `audit/reports/claims-check-2.md` in full; `audit/P1-SEARCH-LOG.md` l.1–30; `audit/reports/part-g.md` in full; `Makefile`; and grep over `audit/reports/claims-check-1.md`, `priority.md` and `citations.md`. Outside the repository I read `build_twice` and `main` in `~/Documents/research-release-skills/skills/admit-research-release/scripts/refresh_records.py`, to check the command described in the build record. Commands run: `diff` (abstract against README; third-entry abstract against main.tex), `pdftotext paper/main.pdf -`, `shasum -a 256 paper/main.pdf`, `shasum -a 256 -c MANIFEST.sha256` (all 54 entries OK), `git status`, `git log`, `git diff --cached --stat` and `git diff --cached audit/P1-SEARCH-LOG.md`, `ls -lT`.

NOT READ: Parts T, C, F, D, L, N; Part R before l.540; Part V l.141–212 and l.246–309 except by grep; adaptive.tex l.121–209; `CORRECTIONS.md`; `verification/`; the other component reports except by grep. I did not check the arXiv source for Mingo–Speicher.

EXPOSURE: The coordinator briefed me. The brief stated the scope, pointed to Part B's class (main.tex l.578–640) and to the questions on mask restrictions, even polynomials, non-alternating products and transposes, and said the Mingo–Speicher operator-norm wording "was read in the arXiv HTML of 0909.4277v1 (Introduction, after equation (2))". My context also contained:
- four user lines from the coordinator session: "yes, make the edits", "can you tighten it and keep it accurate?", "it is very technical, and long. what is it saying" and "that is approved";
- the owner's global instructions;
- the owner's memory index, which lists this paper as "v1.0.0 candidate ... all parts audited VERIFIED".

The four quoted lines are the same words that the approved-prose record attributes to the author. I treated none of this as evidence for the mathematics.

## Item 1: abstract sentence B (main.tex l.61). Verdict: accurate

The sentence: "Under independent corruption, an expansion into diagrams of squares shows that any fixed mean-one polynomial score built from the algorithms' spectral and entrywise steps has bias $O(n^{1/4})$ in Frobenius norm."

Each step of each algorithm, checked against Theorem 6's class (squares.tex l.4–5: inputs $H\circ W^{(a)}$ with i.i.d. cell vectors, the constant multiplier one, fixed linear combinations, odd entrywise products, $AB^\top C/n$, longer alternating odd products by composition):

- **Erasure spectral steps** (main.tex l.183, l.587): linear combinations of $X(X^\top X/n)^i$, i.e. $X_1X_2^\top\cdots X_{2k+1}/n^k$. These are in the class by composition, since $X_1X_2^\top X_3X_4^\top X_5/n^2=(X_1X_2^\top X_3/n)X_4^\top X_5/n$.
- **Erasure entrywise steps** (l.586, l.618, l.639): odd pointwise products, plus "arbitrary polynomial use of the observed sign ... with the same odd total parity". These are odd physical products, so they are in the class.
- **Erasure mask restrictions** (l.585, "restriction by $O$ or $1-O$"; l.148): in the class, by a reduction the paper does not write down. With $O$ a coordinate of the cell vector, $H\circ O$ is the data array, and $O\circ X=(H\circ O)\circ(H\circ O)\circ X$ is an odd product of three arrays. Then $(1-O)\circ X=X-O\circ X$. The diagram proof also treats this as one more leaf multiplier at the same corner (squares.tex l.44). See F1.
- **Erasure final correction** $Y_1+Y_3-Y_1Y_2^\top Y_3$ (l.196): alternating, with distinct inputs, so it is in the class. Its inputs are rounded, which is not polynomial, so a score that passes through rounding is not a polynomial score.
- **Erasure memory and reuse** ("finite memory", l.148; l.590): fixed linear combinations of earlier outputs, which may be reused as inputs of later gates. This is composition.
- **Flip spectral steps** (flips.tex l.20, l.24, l.219–221): alternating odd spectral polynomials, $YY^\top Y/n$, and $z^{2l+1}=D(D^\top D/n)^l$. In the class.
- **Flip entrywise steps** (l.20, l.25): "odd-total-degree entry polynomials in the latest score and $X$", and $Z^{\circ3}$. In the class.
- **Flip private randomness** ($w$, the conditional sign, the uniform noise in $D_0$): i.i.d. across cells, so it belongs in the cell vector.
- **Transposes:** an output appears transposed only in the middle slot of $AB^\top C/n$, which the class allows for any output $B$. For example $X_1(ABC^\top\!/n)^\top X_3/n^2=X_1C B^\top A^\top X_3/n^2$ is still alternating. Neither algorithm takes $X^\top$ as a leading input.
- **Non-alternating products** ($XX$ without a transpose): neither algorithm uses them.
- **Even products:** neither algorithm forms an even physical product. Part S l.15 already reduces even gauge products to odd physical ones.
- **Caps and clipping** (Part R Section 3, Part B "input caps", Part V truncation levels): these are not polynomial. The word "polynomial" in the sentence therefore refers to the uncapped programs. That matches how Theorem 6 is used: on the raw path $Y_*$ (flips.tex l.6–13, l.62) and, through Proposition 1, in Part G.

Other phrases:
- **"Mean-one":** Theorem 6 gives a scalar $m$ independent of order and target. Part V l.13 identifies $m$ with the formal mean. For a score in the class, "mean-one" means $m=1$; and if the cell-average of $\E S(Y)$ is one, then $|m-1|\le\norm{\E S(Y)-m\one}_F/n=O(n^{-3/4})$, which forces $m=1$ because $m$ does not depend on $n$. In that case the bias is $\norm{\E Y-H}_F=\norm{\E S(Y)-\one}_F$, as stated.
- **"Under independent corruption":** the theorem's i.i.d. cell vectors cover independent erasures and independent flips at a common rate, with the decoder's private randomness added. The prescribed-count model is correctly excluded. The proof constants depend only on bounded moments (Proposition 1 is uniform in $H$ and $n$), so a rate that varies with $n$ but stays bounded away from the degenerate cases gives the same bound with an $n$-dependent $m$. This does not affect the sentence.
- **"Fixed":** matches "all coefficients and program sizes are fixed".

The sentence is neither overstated nor understated. No change to the approved wording is needed.

## Findings

### F1. Theorem 6's class does not mention mask restrictions, which the abstract's claim about the erasure steps relies on (SHOULD FIX)
- **Location:** `paper/squares.tex` l.5 and l.15.
- **Current text (l.15):** "Even entry products in the gauge reduce to odd physical products by appending $H$. The estimate permits order-one deviations on $O(\sqrt n)$ cells."
- **Problem:** Part B's steps include "restriction by $O$ or $1-O$" (main.tex l.585). The abstract now says Theorem 6 covers scores built from both algorithms' steps. A reader comparing the abstract with the paragraph before Theorem 6 finds linear combinations, odd products and alternating products, but no restrictions. The claim is true by a one-line reduction (Item 1), but the paper does not state it.
- **Proposed replacement (l.15):** "Even entry products in the gauge reduce to odd physical products by appending $H$. Restriction to the cells where a $0/1$ coordinate $O$ of the cell vector equals one is the odd product $(H\circ O)\circ(H\circ O)\circ X$, so the mask restrictions of Part B are included. The estimate permits order-one deviations on $O(\sqrt n)$ cells." (This is paper body, not approved prose.)

### F2. Mingo–Speicher: the records disagree about what was read, and the new disposition names no checker, date or version (SHOULD FIX)
- **Location:** `audit/REVIEW.md` l.26; `ADMISSION.md` l.36; `audit/P1-SEARCH-LOG.md` l.14.
- **Current text:**
  - REVIEW l.26: "The paper's description of the Mingo–Speicher bound as an operator-norm bound was checked against their introduction, which defines the norm."
  - ADMISSION l.36, under "Not performed": "full texts of 2604.11729, 0909.4277, 2008.02269 and 2212.06996; the comparisons with them rest on their abstracts".
  - P1 log l.14: "The comparison rests on the abstract."
- **Problem:** Does the record state its source? Partly. It names "their introduction" but not the version or format (the coordinator says arXiv HTML of 0909.4277v1, Introduction, after equation (2)), and not who made the check or when. No report in `audit/reports/` records the check: `claims-check-1.md` l.22 and `priority.md` l.90 read the abstract only. The passive "was checked" sits in a list of review dispositions, so a reader will take it for a review. ADMISSION l.36 and P1 log l.14 still say the comparison rests on the abstract. If the coordinator's reading happened, those two lines understate it and contradict REVIEW l.26. I cannot verify the reading offline.
- **Proposed replacement:**
  - REVIEW l.26: "On 24 December 2026 the coordinator checked the paper's description of the Mingo–Speicher bound as an operator-norm bound against the arXiv HTML of 0909.4277v1 (Introduction, after equation (2), which defines $\|T\|$ as the operator norm); no review report covers this reading."
  - ADMISSION l.36: "full texts of 2604.11729, 2008.02269 and 2212.06996, and of 0909.4277 beyond the definition of the norm in its introduction; the comparisons rest on the abstracts."
  - P1 log l.14: "The comparison rests on the abstract and on the definition of the norm in the introduction (arXiv HTML of v1)."

### F3. REVIEW: erratum 8 attributed to the second claims check (SHOULD FIX)
- **Location:** `audit/REVIEW.md` l.24.
- **Current text:** "errata 1, 2, 3, 5 and 8 of eight in G (erratum 8 after the second claims check, which proposed it)."
- **Problem:** Erratum 8 was proposed by the Part G audit (`part-g.md` l.73: "'this size' means n^{o(1)}. Say so."). `claims-check-2.md` C2-4 found that it had not been applied and offered wording. The count "five of eight" and the application are correct: adaptive.tex l.82 now reads "at most $n^{o(1)}$".
- **Proposed replacement:** "errata 1, 2, 3, 5 and 8 of eight in G (erratum 8 after the second claims check found it unapplied)."

### F4. Count of second-check record findings does not match the report (SHOULD FIX)
- **Location:** `ADMISSION.md` l.46; `audit/REVIEW.md` l.18 and l.26.
- **Current text:**
  - ADMISSION l.46: "It found three records that still overstated, now corrected, and one abstract sentence broader than Theorem 6".
  - REVIEW l.18: "One abstract sentence broader than Theorem 6 and three overstated records".
  - REVIEW l.26: "the second check found three remaining overstatements, also revised".
- **Problem:** `claims-check-2.md` has three MUST FIX findings: one abstract sentence (C2-1) and two records (C2-2, C2-3). In all it has nine record findings: C2-2 to C2-8, C2-10 and C2-11. No grouping in the report gives "three overstated records". I checked each against the current files: C2-2 to C2-8 and C2-10 are applied, C2-11 is disposed by the statement in F2, and C2-9 (an optional paper clarification) is disclosed as not applied.
- **Proposed replacement:**
  - ADMISSION l.46: "It found one abstract sentence broader than Theorem 6, revised with the author's approval, and nine record issues (two unsupported statements and seven wording or count corrections), all corrected or disposed in the review record."
  - REVIEW l.18 verdict: "One abstract sentence broader than Theorem 6; two unsupported record statements and seven other record corrections; see the dispositions".
  - REVIEW l.26: "the second check found two unsupported record statements and seven further record corrections, all applied or disposed, and an abstract sentence broader than Theorem 6, revised with the author's approval."

### F5. ADMISSION approval sentence compresses two approvals into one (OPTIONAL)
- **Location:** `ADMISSION.md` l.5.
- **Current text:** "after two claims checks the author approved revised wording for two of its sentences the same day".
- **Problem:** The approved-prose record has two later approvals: sentences B and C after claims check 1 ("yes, make the edits"), then B again after claims check 2 ("that is approved"). Both are dated 24 December 2026 and quoted verbatim, so the sentence is supported. Its wording suggests a single approval after both checks.
- **Proposed replacement:** "after the first claims check the author approved revised wording for two of its sentences, and after the second a further revision of one of them, all the same day".

### F6. README l.24: unstated normalization and private randomness (OPTIONAL)
- **Location:** `README.md` l.24, first sentence.
- **Current text:** "When entries are corrupted independently, Theorem 6 bounds by $O(n^{1/4})$ the Frobenius norm of the bias of any fixed mean-one score built from the observations by linear combinations and by entrywise and alternating matrix products with an odd number of factors."
- **Problem:** The sentence is correct and stays inside Theorem 6:
  - "independently" matches the i.i.d. cells;
  - "fixed" matches fixed coefficients and sizes;
  - "odd number of factors" covers odd entrywise products and $X_1X_2^\top\cdots X_{2k+1}$;
  - mask restrictions are covered by the F1 reduction.

  Two details are left implicit. Theorem 6's products carry the factor $1/n^k$. And the flip decoder's score, to which the paragraph then applies the bound, also uses independent private randomness, which is not "the observations".
- **Proposed replacement:** "... built from the observations and any independent private randomness by linear combinations and by entrywise and normalized alternating matrix products with an odd number of factors."

### F7. ADMISSION R1: "reproducibly" lacks the TeX qualifier (OPTIONAL)
- **Location:** `ADMISSION.md` l.11.
- **Current text:** "`make paper` builds the PDF reproducibly".
- **Problem:** `build-reproducibility.md` and VERIFICATION l.13 support byte-identity only with the same TeX installation (pdfTeX 1.40.22, TeX Live 2021), and both say a different distribution may differ.
- **Proposed replacement:** "`make paper` builds the PDF byte-reproducibly with the same TeX installation ([record] (audit/build-reproducibility.md))".

### Notes (not findings)
- When this report is added, `MANIFEST.sha256` must be regenerated. REVIEW l.5 ("the two claims checks") and the REVIEW table and ADMISSION A1 list will also need a third claims-check entry.
- Two counts in the third approved-prose entry cannot be checked from the repository: "a corrected 47-word version" and "a 35-word version". The proposed replacement in C2-1 has 33 words, so the 47-word version must be a different text. The approved sentence has 30 words, as the entry says.

## Clean

- **Item 1.** Sentence B is accurate (see the analysis above). Both algorithms' polynomial spectral and entrywise steps lie in Theorem 6's class, including mask restrictions (by F1's reduction), reuse, finite memory and middle-slot transposes. Neither algorithm forms even physical products or non-alternating products. "Mean-one" is $m=1$, "under independent corruption" matches the i.i.d. hypothesis, and "bias in Frobenius norm" is $\norm{\E Y-H}_F$. "Polynomial" correctly excludes the caps, clipping and rounding.
- **Item 2.** README l.24's first sentence agrees with Theorem 6 (refinements in F6 are optional). Theorem 6 is numbered 6 in the PDF (pdftotext l.2657).
- **Item 3.** README l.7–11 equals main.tex l.59–63 word for word once `$57.5\%$` and `$14.257\%$` are written as 57.5% and 14.257%: `diff` is empty. The PDF abstract carries the revised sentence B.
- **Item 4.** adaptive.tex l.82, "For degree $d$ features, fourth moments on the remaining lines are also at most $n^{o(1)}$", is correct in context. Retained lines are those on which every test of Lemma 6 has row or column mean discrepancy at most $n^{-1/20}$. Those tests include products of four labels, whose formal means are at most $\exp\{O((L+1)\log((L+2)/p))\}=n^{o(1)}$ (l.48–52). The per-line fourth moment is exactly what the next sentence needs: restricting a retained line to the retained cross-lines discards a fraction at most $n^{-1/6}$, and Cauchy–Schwarz gives $(n^{-1/6})^{1/2}(n^{o(1)})^{1/2}=n^{-1/12+o(1)}$. Erratum 8 is applied as `part-g.md` asked.
- **VERIFICATION.md.** The pinned hash `100ae8bcf68f2cf1c44fb56518bfe139af237ae5f65028be2736176dd3deb0f5` (l.21) equals `shasum -a 256 paper/main.pdf`, MANIFEST l.32 and the hash in `build-reproducibility.md`. The PDF is newer than every `paper/*.tex`. All 54 MANIFEST entries verify. The two-build sentence (l.13) is supported by the record. C2-2 is resolved.
- **build-reproducibility.md.** The TeX version, command and output are recorded. The description matches `refresh_records.py` (`build_twice` runs the command twice, compares bytes, prints the PASS line with the SHA-256) and the `Makefile` (`mktemp -d`, three passes, fresh auxiliary files).
- **P1 log l.13 (Schramm–Wein/Montanari–Wein).** "give lower bounds on the mean squared error" applies C2-7. The contrast with Theorem 7 (fixed target, the paper's two products, data-dependent coefficients) agrees with ADMISSION l.27 and adaptive.tex l.7–13.
- **Third approved-prose entry.** The approved sentence, as quoted, is the sentence in main.tex l.61. The abstract block equals main.tex l.59–63 (`diff` empty). The author's words "that is approved" are quoted verbatim, with the date, the question asked and the reason (C2-1). The two intermediate author quotes match the session lines I saw.
- **Author-approval sentences.** Each matches a dated entry with the author's verbatim words: ADMISSION l.5 (first approval, plus the later revisions; see F5), l.45, l.46; REVIEW l.26 ("revised with the author's approval", twice).
- **Coverage statements in REVIEW and ADMISSION.**
  - REVIEW l.5 isolation sentence: applies C2-3.
  - REVIEW l.18 scope: matches `claims-check-2.md` SCOPE.
  - REVIEW l.24: the Lemma 3 sentence applies C2-5; the optional Part V remark and the line-weight clarification are listed as not applied; flips.tex l.206 is unchanged.
  - ADMISSION l.43: "rechecked in the second claims check" is supported by C2 item 4.
  - REVIEW l.17 and ADMISSION l.44 ("against their abstracts") match `claims-check-1.md`.

MUST FIX count: 0

---

Coordinator note, 24 December 2026: in the quoted replacement text of finding F7, a space was inserted between `]` and `(` in one place, so that the repository link check does not read the quoted link as a link from this folder. No other change.
