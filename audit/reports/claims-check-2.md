# Claims check 2

Date: 24 December 2026.

STAGE: claims check (wording, hypotheses, records). Proofs were not re-audited beyond what each item needed.

SCOPE: (1) abstract sentence B against Theorem 6 and Part S; (2) abstract sentence C against Theorem 7; (3) README introduction against the abstract; (4) the four Part V wording errata; (5) the record edits made in response to `audit/reports/claims-check-1.md` (F2–F13), and every sentence in `ADMISSION.md` and `audit/REVIEW.md` saying the author approved something.

FILES READ: `paper/main.tex` l.58–98, 145–175, 204–222; `paper/squares.tex` in full; `paper/adaptive.tex` l.1–60 and the lines changed since `f885d30`; `paper/flips.tex` l.56–264; the pre-errata copy of flips.tex (diff only); `README.md` in full; `ADMISSION.md`, `audit/REVIEW.md`, `VERIFICATION.md`, `audit/P1-SEARCH-LOG.md`, `audit/approved-prose-2026-12-24.md`, `audit/reports/claims-check-1.md` in full; the coverage, errata and exposure sections of `part-v.md`, `part-g.md`, `corollary-3.md`, `assembly.md`, `part-s-initial.md`, `part-s-proof.md`, `priority.md`, `citations.md`. I ran `diff`, `pdftotext paper/main.pdf`, `shasum -a 256 paper/main.pdf`, `git status`, `git log`, `git diff --cached` and `git diff f885d30 HEAD -- paper/adaptive.tex`.
NOT READ: Parts T, C, R, B, F, D, L, A, N of main.tex beyond the lines above; flips.tex l.1–55 and 265–309 (except l.6, 11 by grep); adaptive.tex l.61–209 except changed lines; `CORRECTIONS.md`; `limit-formulas.md` beyond grep; the `verification/` tree. No network, no Python, no builds.

EXPOSURE: The brief came from the coordinator and named the expected Part V changes and pointed me to claims-check-1. My context also held the owner's memory index (which lists this paper as "v1.0.0 candidate ... all parts audited VERIFIED") and the coordinator-session line "yes, make the edits", which matches the second approval in the approved-prose record. I treated none of this as evidence.

## Findings

### C2-1. Abstract sentence B: the score class omits Theorem 6's hypotheses (MUST FIX)
- **Location:** `paper/main.tex` l.61; `README.md` l.9 (mirror) and l.24.
- **Current text:** "An expansion into diagrams of squares bounds the Frobenius norm of the bias of any fixed mean-one polynomial score by $O(n^{1/4})$." README l.24: "Theorem 6 bounds the Frobenius norm of the bias of any fixed mean-one polynomial score by $O(n^{1/4})$."
- **Problem:** Theorem 6 (`squares.tex` l.4–13) covers only outputs built from arrays $H\circ W^{(a)}$ with **i.i.d. cell vectors** having all moments, using fixed linear combinations, **odd** entrywise products and matrix products $AB^\top C/n$ (alternating odd products by composition). "Fixed" now covers coefficients and program sizes. But "polynomial score" does not carry the oddness or the alternating product structure, and the sentence names no independence assumption. The literal claim is false outside that class. Take independent flips, $Y=H\circ W$ with $\E W=\mu>0$, and $T=Y/\mu+\one\one^\top$. This is a fixed polynomial (degree one). In the gauge, $\E S(T)=\one+H$, whose average entry is $1+O(n^{-1/2})$, so the score is "mean-one" in any ordinary sense. Yet $\norm{\E S(T)-m\one}_F\ge c\,n$ for every scalar $m$. The same happens for $Y+Y\circ Y$ (even product) or for non-alternating products such as $YY/n$. "Mean-one" means $m=1$ only for outputs already inside Theorem 6's class. The sentence also covers the prescribed-count model, which paragraph 1 of the abstract puts alongside the independent one. Theorem 6 does not cover it, since cells are then dependent; Part V reaches it by conditioning. Claims-check-1 F6 proposed the current wording and did not catch this.
- **Proposed replacement (main.tex l.61, README l.9):** "An expansion into diagrams of squares bounds by $O(n^{1/4})$ the Frobenius norm of the bias of any fixed mean-one score built from odd entrywise products and alternating matrix products of independently corrupted entries."
- **Proposed replacement (README l.24):** "Theorem 6 bounds by $O(n^{1/4})$ the Frobenius norm of the bias of any fixed mean-one score built from odd entrywise products and alternating matrix products of independently corrupted entries."
- **Action:** the abstract and README introduction are under author approval, so this needs a third approval and an approved-prose entry.

### C2-2. VERIFICATION: the dated two-build claim has no record (MUST FIX, or SHOULD FIX if the coordinator holds the record and adds it)
- **Location:** `VERIFICATION.md` l.13; `ADMISSION.md` l.11 ("`make paper` builds the PDF reproducibly").
- **Current text:** "On 24 December 2026 two consecutive builds of the candidate produced byte-identical files with the same TeX installation."
- **Problem:** Claims-check-1 F5 found no record of a two-build comparison. It asked either for the date **and output** to be recorded, or for the claim to be weakened. The disposition added a date and changed "produce" to "produced", which makes it a dated claim about an event. No file in the repository records two SHA-256 values. `audit/reports/*.md` does not record them either. The PDF has also been rebuilt since claims-check-1: its SHA-256 is now `af1923…0b`, matching VERIFICATION l.21 and MANIFEST l.30 (I verified both with shasum). So any comparison made before the abstract edits does not cover the current file. The missing support is a record of two consecutive `make paper` runs on the current sources, giving both SHA-256 values and the TeX version.
- **Proposed replacement (if no record exists):** "`make paper` writes no timestamp into the PDF, so with the same TeX installation the build is designed to be byte-reproducible. A two-build comparison on the candidate commit will be recorded here before the tag." ADMISSION l.11: "`make paper` builds the PDF (a two-build reproducibility check is pending)".

### C2-3. REVIEW: "did not see the others' reports" is false for the claims check (MUST FIX)
- **Location:** `audit/REVIEW.md` l.5.
- **Current text:** "Before the release candidate, separate AI auditors read the parts of the integrated manuscript listed below, each in a separate context. Each wrote one report and did not see the others' reports."
- **Problem:** The table "listed below" now includes the Claims check row (l.17). `claims-check-1.md` l.5 says its auditor read "all nine reports in audit/reports/", as its brief required. This check (claims-check-2) has also read them. So the sentence claims an isolation that did not hold for that row.
- **Proposed replacement:** "Each component auditor wrote one report and did not see the other component reports. The claims checks read all reports, by design."

### C2-4. REVIEW: Part G errata count is wrong and erratum 8 is undisposed (SHOULD FIX)
- **Location:** `audit/REVIEW.md` l.23.
- **Current text:** "wording errata were applied, all four in V and errata 1, 2, 3 and 5 of seven in G. In G, erratum 7 is superseded by Corollary 3, and errata 4 and 6 (the weight wording in Lemma 6 and notation overloads) were not applied."
- **Problem:** `part-g.md` l.58–73 lists **eight** errata. Erratum 8 asks that "this size" at adaptive.tex l.82 ("fourth moments on the remaining lines have at most this size") be stated as $n^{o(1)}$. It was not applied (l.82 is unchanged since `f885d30`) and is not disposed. Claims-check-1 F10 made the same miscount and asked for confirmation against adaptive.tex. I confirmed that errata 1 (l.54), 2 (l.168), 3 (l.112) and 5 (l.79) are applied, and that 4, 6 and 8 are not.
- **Proposed replacement:** "Wording errata were applied: all four in V, and errata 1, 2, 3 and 5 of eight in G. In G, erratum 7 is superseded by Corollary 3; errata 4, 6 and 8 (the weight wording in Lemma 6, notation overloads, and "this size" meaning $n^{o(1)}$ at adaptive.tex l.82) were not applied." Alternatively, apply erratum 8, a one-word clarity edit: "have at most size $n^{o(1)}$".

### C2-5. REVIEW: "None changes a statement" does not fit the Lemma 3 erratum (SHOULD FIX)
- **Location:** `audit/REVIEW.md` l.23 (also the heading of `part-v.md` errata, l.86).
- **Current text:** "None changes a statement."
- **Problem:** The Part V erratum at flips.tex l.120–121 changes the text of Lemma 3 (`clip`). The hypothesis $\norm V_F\le n2^{2B}$ now holds "surely", and the conclusion now holds "uniformly over $B$ in this range". The content is unchanged in effect, and I checked this. The proof already used a sure bound: l.134 says "bounded in Frobenius norm by $nL$", and l.194 says "cost of the discarded events ... $O(n^{-8}nL)$". Both applications satisfy it surely: $Y_j$ by (lip), and $E$ via the deterministic bound $C_fn$ at l.219. The uniformity is needed at l.207–209, where $J+1$ applications with $B$ up to $A(J+1)$ are summed, and the proof supplies it because $L$, $1/\eta_l$ and $1/\tau_l$ are fixed powers of $\log n$ for $B\le C_t(1+\log\log n)$. Still, a statement's wording changed, so the record should say so.
- **Proposed replacement:** "None changes a theorem. One makes explicit in Lemma 3 a sure Frobenius bound and a uniformity in $B$ that its proof and its applications already used."

### C2-6. ADMISSION: approval sentence describes only the first approval (SHOULD FIX)
- **Location:** `ADMISSION.md` l.5.
- **Current text:** "On 24 December 2026 the author approved the abstract, which is also the README introduction, with three edits the author chose (approved text)."
- **Problem:** `audit/approved-prose-2026-12-24.md` records two approvals: the abstract with edits A, B and C ("A > yes B. yes. C. yes. abstract > yes."), then revised sentences B and C ("yes, make the edits"). The current abstract is the result of both. The second approval superseded first-round edits B and C. The sentence is true of the first approval but does not describe the abstract now in the paper. (ADMISSION l.45 and REVIEW l.25 do mention the revision; both are supported by the record.)
- **Proposed replacement:** "On 24 December 2026 the author approved the abstract, which is also the README introduction, with three edits the author chose, and later the same day approved revised wording for two of its sentences (approved text)."

### C2-7. P1 log: low-degree results described as "bound" (SHOULD FIX)
- **Location:** `audit/P1-SEARCH-LOG.md` l.13.
- **Current text:** "Schramm and Wein (arXiv:2008.02269) and Montanari and Wein (arXiv:2212.06996) bound the mean squared error of every polynomial of a given degree in planted models with random signals."
- **Problem:** Claims-check-1 F7 noted that these are lower bounds ("Bound" should be "lower-bound"). main.tex l.219 and ADMISSION l.27 were corrected; this sentence was not. Unqualified, "bound the mean squared error" reads as an upper bound.
- **Proposed replacement:** "... give lower bounds on the mean squared error of every polynomial of a given degree in planted models with random signals."

### C2-8. REVIEW: "exactly what each review covered" overstates (SHOULD FIX)
- **Location:** `audit/REVIEW.md` l.25.
- **Current text:** "Claims check: the records now state exactly what each review covered."
- **Problem:** C2-3 and C2-4 show two coverage statements that are still inaccurate.
- **Proposed replacement:** "Claims check: the coverage statements flagged by the claims check were corrected."

### C2-9. Part V erratum 2 leaves the weight step implicit (OPTIONAL)
- **Location:** `paper/flips.tex` l.206.
- **Current text:** "by comparison to $H$, since the variance on a line is at most the mean of $|Y_0-H|^2$ there."
- **Problem:** The bound $2^{1-60A}$ also needs the fact that a positive line weight forces $e_\ell<2\cdot2^{-60A}$, so that the weighted line variance is at most $w_\ell^2e_\ell$. The next sentence states the analogue for $q_\ell$ explicitly. This one does not.
- **Proposed replacement:** "... since the variance on a line is at most the mean of $|Y_0-H|^2$ there, which is $e_\ell<2^{1-60A}$ on any line of positive weight."

### C2-10. Part V optional remark undisposed (OPTIONAL)
- **Location:** `audit/REVIEW.md` l.23–26.
- **Problem:** `part-v.md` l.91 suggests one clause explaining the $O(n^{-6})$ at flips.tex l.309. Claims-check-1 F10 noted that it was undisposed, and it still is.
- **Proposed replacement:** add to the Parts V and G disposition: "The optional Part V remark on the $O(n^{-6})$ failure bound was not applied."

### C2-11. Mingo–Speicher description rests partly on recall (OPTIONAL)
- **Location:** `ADMISSION.md` l.44 ("the other three against their abstracts"); `audit/P1-SEARCH-LOG.md` l.14 ("sharp operator-norm bounds ... The comparison rests on the abstract"); `paper/squares.tex` l.41.
- **Problem:** `claims-check-1.md` l.22 says the abstract does not state "in terms of operator norms", and that the checker took that from memory. `priority.md` l.90 likewise read the abstract only. The records say the reference was checked against its abstract, which is true, but the operator-norm wording is not supported by that check.
- **Proposed replacement (P1 log l.14):** "... The comparison rests on the abstract; the operator-norm form of their bound is from the main theorem and was not checked against the full text."

### Note (not a finding)
After this report, ADMISSION l.43 ("the four wording errata in Part V were not rechecked") and REVIEW l.26 ("the four wording errata in Part V were not rechecked by a separate reader") will be out of date. Item 4 below rechecks all four errata. Also add a REVIEW row for this report.

## Clean

- **Item 2, sentence C (main.tex l.63).** Every phrase is supported by Theorem 7 (adaptive.tex l.7–24):
  - "At or above the threshold rate": erasure rate $1-p\ge1-p_*$, which is exactly $p\le p_*$. $D(p)>0$ there by Theorem 3, so the squared-error bound is not empty at $p_*$.
  - "At least a $(\log n)^{-K}$ fraction of entries observed for some fixed $K$": the theorem holds for each fixed $K>0$, so the existential form in the sentence is correct, with $p$ the observed fraction.
  - "Lower bounds on the squared error": assertion 1, $D(p)-O(n^{-c})$.
  - "And on the sign errors of direct rounding": assertion 2, at least $e^{-Cd}n^2$ wrong cells, under a global tie sign with observations filled in.
  - "Scores built from the same entrywise and matrix products": raw odd entrywise and alternating odd products (l.10).
  - "Slowly growing degree": $d=o(\log n/\log\log n)$, and $o(\log n/(\log\log n)^2)$ for signs.
  - "Scalar coefficients and a final row and column fit chosen after seeing the data": l.11 and l.13. This understates, since the programs may also depend on the data.

  No hypothesis is missing. Both sampling models are covered (l.7). The probability statement is implicit, as it is for the rest of the abstract.
- **Item 1, parts of sentence B that are correct.** "Fixed" matches "All coefficients and program sizes are fixed". "Mean-one" agrees with $m=1$ within the class, and any $m\ne0$ rescales to it. "Bias" is $\E S(Y)-m\one$. The bound is uniform over the target (Proposition 1, $C_D$ independent of $H$). "Expansion into diagrams of squares" matches squares.tex l.17–44 and 110.
- **Item 3.** README l.7–11 equals abstract l.59–63 with `$57.5\%$` and `$14.257\%$` written plainly: `diff` is empty. The compiled PDF abstract (pdftotext) carries the revised sentences B and C.
- **Item 4, the four Part V errata.** The diff shows exactly four changes (l.79, 120–121, 206, 254). Each new wording is correct in context:
  - l.254 "$X=Z$": the transfer inequality (l.101) uses $X,Z$, and with $X=Z$ the max term vanishes. The spectral cost expansion through $1-\Omega=P_0\one+\one P_1-P_0\one P_1$ gives $\norm{T+T^\top}_{\op}+2\norm{P_0EP_1}_{\op}/\sqrt n$, as stated. The remainder satisfies the second assertion of Lemma 3: support $\le2\beta n^2\le2^{-16A}n^2$, with a sure Frobenius bound from $C_fn$. $X$ also names the report at l.214; the overload is local and harmless.
  - l.206 "comparison to $H$": a cell's variance is at most $\E|Y_0-H|^2$ there, and the weighted line mean is at most $w_\ell^2e_\ell$ (see C2-9). Lip and size bounds come from (lip) with $j=0$.
  - l.120–121 "surely" and "uniformly over $B$": checked under C2-5. The B range covers $B=A(j+1)$ for $j\le J=O(\log\log n)$.
  - l.79 "$100A(j+1)+1001A$": the weight in $Q_\ell^2$ is $2^{100A(j+1)}$, and the target is $2^{-1000A}$ after extracting $2^{-1001A}$. With $A=D_*(t+1)^2$, $4^{t+j-1}$ dominates $(t+1)^2(j+1)$ uniformly in $j\ge1$ as $t\to\infty$.

  No theorem statement changed; Lemma 3's wording did (C2-5). Each change matches `part-v.md` errata 1–4.
- **Item 5, dispositions applied as intended.**
  - F2: REVIEW l.16–17 and ADMISSION l.44 match the replacement text and are supported by `citations.md` l.3 and `claims-check-1.md` l.5.
  - F3: REVIEW l.15, l.26 and ADMISSION l.43 match `corollary-3.md` COVERAGE. That coverage includes Part G errata 1, 2, 3 and 5 (adaptive.tex l.54, 168, 112, 79) and the Part F repair (main.tex l.706–724).
  - F4: ADMISSION l.42 and REVIEW l.14 match `assembly.md` COVERAGE. The Lemma 3 constants are covered by `part-v.md` l.29–38, which supports "from the ... component audits".
  - F5: the replay sentence is fixed (VERIFICATION l.15). The two-build sentence is not (C2-2).
  - F7: main.tex l.219 and ADMISSION l.27 are applied; P1 log l.13 is applied only in its second sentence (C2-7).
  - F8: ADMISSION l.19 and l.34–37 are applied and match P1 log l.66–73.
  - F9: REVIEW l.5 and README l.71 are applied. "Owner's project notes" fairly paraphrases the reports' "memory index", and both Part S reports say they disregarded it.
  - F10: applied with a miscount (C2-4).
  - F11: main.tex l.209 is applied.
  - F12: README l.57 is applied and agrees with P1 log l.12 and ADMISSION l.24.
  - F13: P1 log l.12 is applied and matches `priority.md` l.70.
  - F1 and F6: applied with the approved wording, as recorded in `approved-prose-2026-12-24.md` l.31–33.
- **Approval sentences.** ADMISSION l.45 and REVIEW l.25 ("revised with the author's approval") are supported by the second approval (approved-prose l.25–33). ADMISSION l.5 is supported for the first approval (see C2-6). ADMISSION l.10 and REVIEW l.17 ("approved abstract edits") are supported.
- **Pinned PDF hash.** `paper/main.pdf` SHA-256 `af1923909958ec2d7efb174836adda7f3ccec4dcea194eafd7a3dfe420ce4d0b` equals VERIFICATION l.21 and MANIFEST l.30.

MUST FIX count: 3
