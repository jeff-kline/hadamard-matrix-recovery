# Claims check 4

Date: 24 December 2026.

STAGE: claims check (wording, hypotheses, records). Read-only. I wrote only this report. I did not run builds, scripts, Python, numerics or network access.

SCOPE: the text added after `audit/reports/claims-check-3.md`:
1. `paper/squares.tex` l.15, the mask-restriction sentence after Theorem 6;
2. `CORRECTIONS.md` l.14;
3. `ADMISSION.md`: the approval sentence (l.5), the second and third claims-check bullets (l.46–47), the R1 row (l.11), the full-text bullet under "Not performed" (l.36) and the **Repository.** paragraph (l.57);
4. `audit/REVIEW.md`: the isolation sentence (l.5), the claims-check 2 and 3 rows (l.18–19), the "Claims checks" disposition (l.27) and the "Parts V and G" disposition (l.25);
5. the Mingo–Speicher bullet in `audit/P1-SEARCH-LOG.md` (l.14), the third entry of `audit/approved-prose-2026-12-24.md` and `audit/build-reproducibility.md`;
6. a consistency sweep over `README.md`, `ADMISSION.md`, `VERIFICATION.md`, `CORRECTIONS.md`, `CITATION.cff` and `audit/REVIEW.md`.

FILES READ:
- in full: `ADMISSION.md`, `CORRECTIONS.md`, `audit/REVIEW.md`, `README.md`, `CITATION.cff`, `VERIFICATION.md`, `audit/build-reproducibility.md`, `audit/approved-prose-2026-12-24.md`, `audit/reports/claims-check-3.md`, `Makefile`;
- in part: `paper/squares.tex` l.1–30; `paper/main.tex` l.578–592 (Part B model), plus grep for mask restrictions, for the definition of $X$ and for the part headings; `paper/adaptive.tex` l.1–40 (Theorem 7) and l.52–57; `paper/flips.tex` l.79, 119–121, 206 and 254; `audit/P1-SEARCH-LOG.md` l.1–30 and 60–80;
- from the reports: `claims-check-2.md` (finding headings, C2-1, SCOPE, FILES READ, EXPOSURE); `claims-check-1.md` (finding headings and RESOURCES); the errata of `part-v.md` and `part-g.md`; the EXPOSURE, RESOURCES and DEPENDENCIES sections of `assembly.md`, `corollary-3.md`, `limit-formulas.md` and `part-v.md`; the heads of `citations.md` and `priority.md`; grep over every report for 2604.11729 and for what was read.

Commands run:
- `git log --all --graph`, `git branch -a -vv`, `git for-each-ref`, `git status`, `git cat-file -t f885d30`, `git log -1 --format='%H %P'`;
- `shasum -a 256 paper/main.pdf` and `shasum -a 256 -c MANIFEST.sha256` (all 55 entries OK; the manifest lists every tracked file except itself);
- `pdftotext paper/main.pdf -` and `pdfinfo paper/main.pdf`.

NOT READ: the proofs of Parts T, C, R, F, D, L, A, N, S, V and G beyond the lines above; `verification/` beyond grep of its README; `examination.zip`; `inputs/`. I did not check Mingo–Speicher's text, which is not available offline.

EXPOSURE: the coordinator briefed me. The brief:
- listed the six items;
- said the repository is "branch main, one commit";
- quoted the **Repository.** paragraph's claim about the fresh history.

My context also contained:
- five user lines from the coordinator session: "yes, make the edits", "can you tighten it and keep it accurate?", "it is very technical, and long. what is it saying", "that is approved" and "yes.";
- the owner's global instructions;
- the owner's memory index, which lists this paper as "v1.0.0 candidate local 4306643, all parts audited VERIFIED".

I treated none of this as evidence. The first four lines match the author quotes in the approved-prose record.

## Item 1: `paper/squares.tex` l.15, mathematics. Verdict: correct

The setup of Theorem 6 (l.5) allows arrays $H\circ W^{(a)}$ whose cell vectors are i.i.d. with all moments, the constant multiplier one, fixed linear combinations, odd entrywise products and $AB^\top C/n$. Let $O$ be a $0/1$ coordinate of the cell vector:
- $H\circ O$ is an admissible array.
- Since $H_{ij}^2=1$ and $O_{ij}^2=O_{ij}$, we have $(H\circ O)\circ(H\circ O)=O$. So for any output $X$ of the class, $(H\circ O)\circ(H\circ O)\circ X=O\circ X$, and this is a product of three factors, which is odd. Theorem 6 then applies to $O\circ X$ with its own scalar.
- Missing cells: $1-O$ is also a $0/1$ function of the cell. It can be appended to the cell vector as a further coordinate, and the cell vectors stay i.i.d. with all moments. That makes $(1-O)\circ X$ the same kind of odd product. Without appending it, $(1-O)\circ X=X-O\circ X$, a fixed linear combination. Either way restriction to the missing cells is covered.

"Part B" is the right reference. Part B's gate list, at main.tex l.585, contains "restriction by $O$ or $1-O$". Two other places also allow mask restrictions:
- Part L (l.823) does, but its networks are not polynomial and lie outside Theorem 6.
- Part G (adaptive.tex l.9) does too, and the same reduction covers it.

The sentence does not say Part B is the only place, so it is not wrong. The PDF has the sentence (pdftotext l.2667–2669).

Two wording gaps remain; see F1.

## Findings

### F1. Part S sentence: $X$ is undefined, and the records credit Part S with "missing cells", which it does not mention (SHOULD FIX)
- **Location:** `paper/squares.tex` l.15. The records that rely on it are `CORRECTIONS.md` l.14 and `audit/REVIEW.md` l.27.
- **Current text:**
  - squares.tex l.15: "Restriction to the cells where a $0/1$ coordinate $O$ of the cell vector equals one is the odd product $(H\circ O)\circ(H\circ O)\circ X$, so the mask restrictions of Part~B are included."
  - CORRECTIONS l.14 and REVIEW l.27: "restriction to the observed or missing cells is an odd product".
- **Problem:**
  - $X$ appears nowhere else in Part S. Elsewhere in the paper $X$ is sometimes the observed array (main.tex l.1047: $X=H\circ S$; Part G: $X=O\circ H$). With that reading the identity is trivial, and it would not cover restriction of a general output.
  - Part B restricts by $O$ or $1-O$. The sentence treats only "equals one". It covers $1-O$ only if the reader sees that $1-O$ may be appended as a coordinate.
  - Both records say Part S covers the missing cells, which the paper does not say.
- **Proposed replacement (squares.tex l.15, paper body, not approved prose):** "For an output $X$ and a $0/1$ coordinate $O$ of the cell vector, restriction of $X$ to the cells where $O=1$ is the odd product $(H\circ O)\circ(H\circ O)\circ X=O\circ X$; appending $1-O$ as a coordinate gives restriction to the cells where $O=0$. So the mask restrictions of Part~B are included." With this change the two records are accurate as written. If the paper stays unchanged, change both records instead to: "restriction to the cells where a $0/1$ coordinate of the cell vector equals one, such as the observed cells, is an odd product".

### F2. CORRECTIONS calls a subclass "the hypotheses of Theorem 6" (SHOULD FIX)
- **Location:** `CORRECTIONS.md` l.14.
- **Current text:** "The abstract states the hypotheses of Theorem 6 (independent corruption, scores built from the algorithms' spectral and entrywise steps) and the density range and conclusions of Theorem 7."
- **Problem:**
  - Theorem 6's hypotheses (squares.tex l.5) are i.i.d. cell vectors with all moments and fixed programs built from the listed operations.
  - "Scores built from the algorithms' spectral and entrywise steps" is the abstract's narrower class. Claims-check-3 Item 1 showed that it lies inside Theorem 6's class. It is not the theorem's hypothesis.
  - Read literally, the clause says Theorem 6 is stated for the algorithms' steps.
  - The Theorem 7 clause is accurate. The abstract gives $p\ge(\log n)^{-K}$ and an erasure rate at or above the threshold, which is $p\le p_*$. It names both conclusions, squared error and the sign errors of direct rounding, as in adaptive.tex l.20–28.
- **Proposed replacement:** "The abstract's sentence on Theorem 6 now names its independence hypothesis and limits the scores to those built from the algorithms' spectral and entrywise steps, which lie in the class of Theorem 6; its sentence on Theorem 7 states the density range and both conclusions."

### F3. ADMISSION, third claims check: "no false claim", and "the README" overstates what was covered (SHOULD FIX)
- **Location:** `ADMISSION.md` l.47.
- **Current text:** "**Third claims check** of the revised sentence, the README and the records (…). It found no false claim; it confirmed that both algorithms' polynomial steps lie in the class of Theorem 6, and its record corrections and a one-sentence clarification in Part S were applied."
- **Problem:**
  - Claims-check-3 found three record statements that were false:
    - F3: REVIEW said the second claims check "proposed" erratum 8, but `part-g.md` proposed it.
    - F4: the counts "three overstated records" and "three remaining overstatements" match no grouping in `claims-check-2.md`.
    - F2: REVIEW and ADMISSION disagreed about the Mingo–Speicher reading, so one of them was false.
  - What claims-check-3 found was no error in the paper and an accurate sentence B, with MUST FIX count 0.
  - "The README": claims-check-3 read README l.1–40 and checked l.7–11 and the first sentence of l.24. The REVIEW row (l.19) states this scope correctly. The bullet also omits Part G erratum 8, which was in scope.
- **Proposed replacement:** "**Third claims check** of the revised sentence, the README introduction and its sentence on Theorem 6, Part G erratum 8 and the records revised after the second check (report link unchanged). It found the revised sentence accurate, confirmed that both algorithms' polynomial steps lie in the class of Theorem 6, and found no error in the paper. It found three record errors (a misattributed erratum, a miscount of the second check's findings, and records that disagreed about the Mingo–Speicher reading) and made two optional record suggestions. All five were applied, together with a one-sentence clarification in Part S. Its optional README suggestion was not applied."

### F4. REVIEW: "No false claim" and "four record corrections" do not match claims-check-3 (SHOULD FIX)
- **Location:** `audit/REVIEW.md` l.19 (verdict column) and l.27.
- **Current text:**
  - l.19: "No false claim; one clarification for Part S and four record corrections; see the dispositions".
  - l.27: "At its suggestion Part S now says that restriction to the observed or missing cells is an odd product, and four record statements were corrected; its optional wording suggestions for the README were not applied."
- **Problem:**
  - "No false claim": see F3.
  - Claims-check-3 has five record findings, all applied: F2, F3, F4 (SHOULD FIX) and F5, F7 (OPTIONAL). F7 was applied in modified form, as ADMISSION l.11 now reads.
  - Counted by statement instead, F2 and F4 each touch three statements and F3, F5 and F7 one each, nine in all.
  - "Four" matches neither count.
  - The README suggestion is one finding, F6.
- **Proposed replacement:**
  - l.19: "Revised sentence accurate; no error in the paper; one clarification for Part S, three record errors and two optional record suggestions, all applied; one README suggestion not applied".
  - l.27: "At its suggestion Part S now says that restriction to the observed or missing cells is an odd product (see F1 of claims-check-4). The three record errors it found (a misattributed erratum, a miscount and a disagreement about the Mingo–Speicher reading) were corrected and its two optional record suggestions applied; its optional wording suggestion for the README was not applied."

### F5. Full texts: the citation audit read 2604.11729, and the P1 log contradicts itself on 0909.4277 (SHOULD FIX)
- **Location:** `ADMISSION.md` l.36; `audit/P1-SEARCH-LOG.md` l.73.
- **Current text:**
  - ADMISSION l.36: "full texts of 2604.11729, 2008.02269 and 2212.06996, and of 0909.4277 beyond the definition of the norm in its introduction; the comparisons rest on the abstracts;"
  - P1 log l.73: "Full texts of 2604.11729, 0909.4277, 2008.02269 and 2212.06996; the comparisons rest on their abstracts."
- **Problem:**
  - `citations.md` l.33 checked the paper's citation of 2604.11729 against "arXiv 2604.11729v1 … Def. 3.4, p.20", which is full text, not the abstract. The statement is true of the prior-work comparison (`priority.md` l.88, l.110: "Abstract read only") but not of the release as a whole.
  - P1 log l.73 was not updated with the Mingo–Speicher change. It contradicts l.14 of the same file ("rests on the abstract and on the definition of the norm in the introduction") and ADMISSION l.36.
  - The ADMISSION bullet also ends "the comparisons rest on the abstracts", which no longer holds for 0909.4277.
- **Proposed replacement:**
  - ADMISSION l.36: "for the prior-work comparison, full texts of 2604.11729, 2008.02269 and 2212.06996, and of 0909.4277 beyond the definition of the norm in its introduction; those comparisons rest on the abstracts and that definition (the citation audit separately checked the paper's citation of 2604.11729 against its v1);"
  - P1 log l.73: "Full texts of 2604.11729, 2008.02269 and 2212.06996, and of 0909.4277 beyond the definition of the norm in its introduction (arXiv HTML of v1); the comparisons rest on the abstracts and that definition."

### F6. VERIFICATION cites a commit that is not in this repository (SHOULD FIX)
- **Location:** `VERIFICATION.md` l.15.
- **Current text:** "The logs were generated when the calculations were integrated in commit `f885d30`, and the scripts and logs have not changed since."
- **Problem:** `git cat-file -t f885d30` gives "Not a valid object name". This repository has a single root commit, `c2650a3` (no parent), and ADMISSION l.57 says the earlier history was not carried over. A reader of the published repository cannot resolve the commit or check "have not changed since".
- **Proposed replacement:** "The logs were generated when the calculations were integrated, in commit `f885d30` of the earlier private history, which this repository does not contain; the scripts and logs have not changed since."

### F7. Approved prose, third entry: wording that reverses who asked, and versions not quoted (SHOULD FIX)
- **Location:** `audit/approved-prose-2026-12-24.md` l.49.
- **Current text:** "The author was shown the approved sentence and a corrected 45-word version (described to the author as 47 words, a miscount), and asked: "can you tighten it and keep it accurate?" A 35-word version listing the products was shown; …"
- **Problem:**
  - Who asked:
    - In the first two entries, "was asked: …" introduces the question put to the author.
    - Here "was shown … and asked: "can you tighten it…"" reads the same way, as a question put to the author.
    - In fact these are the author's words: the session line I saw is the user's.
  - Unchecked counts:
    - Neither the 45-word nor the 35-word version is quoted anywhere in the repository or the reports, so neither count can be checked.
    - The only candidate in the reports is C2-1's proposed replacement, which has 33 words. A reader would naturally take "a corrected version" to be that text, and the count would then be wrong.
  - Verified: the approved sentence has 30 words, as stated, and matches main.tex l.61.
  - Minor: "covers only scores built from odd entrywise products and odd alternating matrix products" leaves out the fixed linear combinations that Theorem 6 allows (squares.tex l.5; C2-1 lists them).
- **Proposed replacement:** "The author was shown the approved sentence and a corrected 45-word version, not the 33-word replacement proposed in C2-1 (described to the author as 47 words, a miscount), quoted here: "…". The author replied: "can you tighten it and keep it accurate?" A 35-word version listing the products was shown: "…". The author answered: "it is very technical, and long. what is it saying". …" Fill in the two quotations from the session. Also replace "covers only scores built from odd entrywise products and odd alternating matrix products" with "covers only scores built by fixed linear combinations, odd entrywise products and odd alternating matrix products".

### F8. REVIEW: "the three claims checks read the earlier reports" overstates the second and third checks (OPTIONAL)
- **Location:** `audit/REVIEW.md` l.5.
- **Current text:** "Each part auditor wrote one report without seeing the others' reports; the three claims checks read the earlier reports."
- **Problem:**
  - First half: supported. No component report lists another report among what it read (assembly RESOURCES l.92, corollary-3 l.45–46, limit-formulas l.93, part-v l.100, part-g, citations, priority). See the note on `part-v.md` below.
  - Second half:
    - `claims-check-1.md` l.5 read all nine reports.
    - `claims-check-2.md` l.9 read claims-check-1 in full and only the coverage, errata and exposure sections of the others.
    - `claims-check-3.md` l.9–11 read claims-check-2 and part-g in full, grepped three others, and did not read the rest.
  - The count will also change to four once this report is added.
- **Proposed replacement:** "Each part auditor wrote one report without seeing the others' reports. The claims checks saw earlier reports: the first read all of them, the later ones the reports or sections relevant to their scope."

### F9. REVIEW "Claims checks" disposition: the sentence on two revised abstract sentences sits under the third check (OPTIONAL)
- **Location:** `audit/REVIEW.md` l.27.
- **Current text:** "… no review report covers this reading. Two abstract sentences were revised with the author's approval (see the approved prose)."
- **Problem:** The sentence describes the result of the first check (sentences B and C). Placed after the third check and the Mingo–Speicher note, it reads as a third-round revision. Sentence B was in fact revised three times.
- **Proposed replacement:** Move it into the first-check sentence: "the first check found records that overstated what a review covered, which were revised, and two abstract sentences that were revised with the author's approval (see the approved prose)."

### F10. ADMISSION A1 status names a pending check that has already been done (OPTIONAL)
- **Location:** `ADMISSION.md` l.10.
- **Current text:** "PENDING (claims check of the approved edits and final rerun at freeze)".
- **Problem:** Three claims checks of the approved edits are recorded in the same file, l.45–47. What remains is the disposition of this check and the rerun at freeze.
- **Proposed replacement:** "PENDING (disposition of the fourth claims check and final rerun at freeze)".

### Notes (not findings)
- **Repository paragraph.** `git log --all` is consistent with ADMISSION l.57:
  - `main` is one root commit, `c2650a3` "Release candidate for version 1.0.0", with no parent, identical to `origin/main`.
  - The branches `lean`, `lean-cut`, `lean-lc` and `lean-sq` descend from it. Only `main` has a remote-tracking ref.
  - Adding this report and its dispositions makes a second commit on `main`. After that, "whose first commit is this release candidate" describes an earlier state of the candidate, unless `main` is squashed again or the sentence is reworded (for example "whose first commit is the release candidate of 24 December 2026").
  - "Is private" cannot be checked offline.
- **Re-records.** After this report, `MANIFEST.sha256` needs regenerating. REVIEW also needs a row for this check, and ADMISSION A1 a bullet. REVIEW l.5's "three" needs updating (F8).
- **`part-v.md` l.100** lists "REVIEW.md and STATUS.md" among the files read. `STATUS.md` is not in this repository, and I cannot tell whether it summarized other component audits. If it did, the isolation sentence in REVIEW l.5 needs a qualification for Part V.
- **Mingo–Speicher.** I could not check the coordinator's reading of the arXiv HTML of 0909.4277v1. REVIEW l.27 says no review report covers it, which is accurate. Claims-check-3 only records the coordinator's statement, in its EXPOSURE section.
- **ADMISSION l.46**, "all corrected or disposed in the review record": several of these corrections were made outside the review record (VERIFICATION, ADMISSION, P1 log). A comma after "corrected" removes the misreading.

## Clean

- **Item 1.** The identity and the parity are correct within Theorem 6's setup. Restriction to the missing cells is covered, by appending $1-O$ or by a linear combination. Part B is where the polynomial class lists "restriction by $O$ or $1-O$" (main.tex l.585). The PDF carries the sentence. See F1 for the wording gaps.
- **Item 2.** "The density range and conclusions of Theorem 7" is accurate (F2 explains why). "Part V and Part G received wording errata; no theorem changed" is accurate. The Part V errata changed a lemma (Lemma 3, "surely", "uniformly over $B$"), and no theorem statement changed.
- **Item 3, approval sentence (l.5).** It names three approvals in the record's order: the abstract with edits A, B and C ("A > yes B. yes. C. yes. abstract > yes."); B and C after the first check ("yes, make the edits"); and B again after the second check ("that is approved"). All are dated 24 December 2026.
- **Item 3, second claims-check bullet (l.46).** The scope matches `claims-check-2.md` SCOPE. "One abstract sentence … and nine record issues (two unsupported statements and seven wording or count corrections)" matches C2-1 plus C2-2 to C2-8, C2-10 and C2-11. C2-9 is a paper clarification and is disclosed as not applied in REVIEW l.25.
- **Item 3, R1 row (l.11).** "Reproducibly with the same TeX installation" is supported by `audit/build-reproducibility.md` (two identical builds, pdfTeX 1.40.22, TeX Live 2021). The link target exists. `pdfinfo` shows no dates, and main.tex l.6–7 suppresses the date and the trailer ID.
- **Item 4, REVIEW claims-check 2 row (l.18).** The scope matches `claims-check-2.md` SCOPE items 1–5. The verdict matches its findings.
- **Item 4, REVIEW claims-check 3 row (l.19), scope column.** It matches `claims-check-3.md` SCOPE.
- **Item 4, "Parts V and G" (l.25).** Each clause checks against the reports and the paper:
  - All four Part V errata are present: flips.tex l.254 "taking $X=Z$", l.206 "comparison to $H$", l.119–121 "surely" and "uniformly over $B$", l.79 "$100A(j+1)+1001A$".
  - Part G errata 1, 2, 3, 5 and 8 are applied (8 at adaptive.tex l.82; the PDF reads "at most $n^{o(1)}$").
  - Erratum 7 ($C_0=8$) is superseded by Corollary 3 ($C_0=1$, corollary-3 E1).
  - Erratum 4 is unapplied: adaptive.tex l.52 and l.57 still read "through weight $L$". The PDF prints Lemma op as Lemma 6 and Lemma clip as Lemma 3, matching the REVIEW wording.
  - The attribution "after the second claims check found it unapplied" matches C2-4.
- **Item 4, "Claims checks" (l.27), apart from F4, F9 and the F1 point.**
  - The second-check counts match the report.
  - "The third check found the revised sentence accurate: both algorithms' polynomial steps lie in the class of Theorem 6" matches claims-check-3 Item 1.
  - The Mingo–Speicher sentence matches claims-check-3 F2's proposal.
- **Item 5, P1 log l.14.** It matches claims-check-3 F2, squares.tex l.41 ("sharp bounds in terms of operator norms") and REVIEW l.27. The inconsistency is at l.73 (F5).
- **Item 5, build record.** The hash `f843ec12ce7c471ff4b3c58ac2938df9322c5b6e73d0ead096a12a01ea51eeab` is the same in four places:
  - `shasum -a 256 paper/main.pdf`;
  - VERIFICATION l.21;
  - MANIFEST l.33;
  - `audit/build-reproducibility.md` l.12.

  The TeX version agrees with VERIFICATION l.13 and the PDF Producer (pdfTeX-1.40.22). The PDF contains the current abstract sentence B, the Part S sentence and erratum 8, so it was built from the current sources.
- **Item 6.** I found no other false statement in `README.md`, `CITATION.cff`, `CORRECTIONS.md`, `VERIFICATION.md`, `ADMISSION.md` or `audit/REVIEW.md`:
  - Lean is described everywhere as in progress on the `lean` branch and not part of 1.0.0.
  - No record calls the repository local.
  - No hash other than the current PDF's is pinned.
  - The only reference to the old history is F6.
  - The coverage statements other than those in F3, F4, F5 and F8 match their reports.

MUST FIX count: 0
