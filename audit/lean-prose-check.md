# Lean prose check

Verdict: CLEAN

This file records the cold checks of every sentence that describes the Lean formalization, against the Lean source in `lean/`, the paper and the recorded evidence. Process-separated AI auditors made them; they are not reviews by a Lean-literate person. The text in this version is draft 9 of the release's Lean prose (sha256 6ee28c4c54eddd6d1dcfbb89bba3e5c5f1d7cbcc6861f0ac3365ff9d916d26ec), as integrated into `README.md` and `paper/main.tex`. Check 7 reviewed the integrated candidate and asked for two fixes. Check 8 found the fixed sentences accurate.

## Check 8: the sentences changed after check 7

Date: 25 December 2026. Reviewer: a process-separated AI auditor (Claude Sonnet), reading files only.

1. README, *Statement fidelity*: OK. `audit/lean-fidelity.md` covers every declaration named in the bullets above it, apart from the Theorem 6 declarations, the four-step calculations and the non-vacuity examples. It finds `GDiagram.prop1` and `GDiagram.uniform` equal to Proposition 1 with arbitrary corner pins, so "Proposition 1" covers them. It checks the Part V steps through its declaration map without a separate verdict for each; "compared" is still fair. `tail_erasure` and `tail_channels` are in the tails audit, and Theorem 6 and its definitions are in the Theorem 6 audit. No audit has `NonVacuity.lean` in its scope. The Theorem 6 audit cites `signHadamardTwo` once, as a witness that sign Hadamard matrices of order 2 exist; that is a use, not an audit of the examples.
2. README, *Theorem 2*, "Lean's statement of Theorem 6 asserts that $m$ exists": OK. `theorem6` in `T6Statements.lean` states `∃ m C : ℝ, …` and gives no value for $m$. Part V identifies the constants through the calculation of Parts C and N.
3. ADMISSION.md, *Repository*: OK. `e20be39` has the single parent `7c0a70b`; `0da0c02` is the tip of `lean`; `git diff e20be39 0da0c02 -- lean` is empty; no stray characters remain.

The three audit files linked from the README exist.

Check 8 verdict: CLEAN.

## Check 7: the text as integrated into the version 1.0.0 candidate

Date: 25 December 2026. Reviewer: a process-separated AI auditor (Claude Sonnet), reading files only; it ran no Lean, lake, Python or build. Text checked: every sentence that describes the formalization in README.md (introduction sentence, *What is new* paragraph, the `make lean` line, the section *Formal verification*), paper/main.tex (abstract sentence, section *Formal verification* and Table 1), VERIFICATION.md, verification/README.md, lean/README.md, ADMISSION.md, audit/REVIEW.md and CORRECTIONS.md, against the Lean source in `lean/`, the paper and its compiled PDF, the pinned axiom report and CI run 51795292425.

Check 7 verdict: FIXES NEEDED (no MUST FIX, two SHOULD FIX; both applied, see check 8).

### Items checked

- README introduction sentence; *What is new* paragraph; `make lean` line (the Makefile target builds and then compares the report with `evidence/`); *Formal verification* introduction; summary paragraph: OK.
- Coverage table: OK. Every numbered result has a row (Theorems 1–7, Proposition 1, Corollaries 1–3, Lemmas 1–7), numbered as in the PDF.
- Proposition 1 and Corollary 3 bullet: OK. `prop1`, `Diagram.prop1_sharp` and `Diagram.tensor_dichotomy` match the sentences, including hypotheses.
- Non-vacuity bullet: OK. `signHadamardTwo`, the diagram with value 1, the diagram with value $1/n$ and `probe_cellModel_nonempty` are as described.
- Theorem 6 bullet: OK. `Prog`, `CellModel`, `AllMoments`, `theorem6`, `theorem6_poly`, `theorem6_absMoment` and the inversion lemma match.
- Theorem 7 and Lemma 6 bullet: OK. `GDiagram.prop1` and `GDiagram.uniform` hold for arbitrary pins, and Part G uses Proposition 1 and Corollary 3 as stated (PDF pages 61–62).
- Theorems 1, 3 and 5 bullet: OK. The test rate $42499/100000$, the degree indices, all eight values in millionths, and the step counts 480 and 311 match the Lean source and the PDF.
- Theorem 2 bullet; Lemmas 2, 4 and 5 bullet (hypotheses of `direction_energy`, constants of `fallback_quadratic` and `margin_budget`); *Not formalized*: OK.
- *Statement fidelity*: SHOULD FIX 1.
- *Earlier formalizations*: OK against `audit/lean-prior-formalizations.md`; nothing in `lean/` uses `IsHadamard`. The outside repositories were not re-checked.
- Paper abstract sentence (claims no more than the table); paper section, table and last paragraph: OK.
- VERIFICATION.md (`make lean` line and `## Lean`), verification/README.md, lean/README.md: OK.
- ADMISSION.md decision sentence, R1 clause and A1 bullet: OK. *Repository* sentence: SHOULD FIX 2. Its commit claims hold: `e20be39` has one parent (`7c0a70b`), and `git diff e20be39 0da0c02 -- lean` is empty.
- audit/REVIEW.md paragraph; CORRECTIONS.md bullet: OK.
- Version 1.0.0 in `lean/lakefile.toml`, `CITATION.cff`, the paper's title block (also in the PDF), the README status line and the README citation line. Dates: 25 December 2026 wherever given; `CITATION.cff` has no date field.
- The count 95: the audit file has 95 `#print axioms` lines, the evidence file 95 lines, and CI reports 95 theorem statements. Only `propext`, `Classical.choice` and `Quot.sound` appear.
- CI run 51795292425: succeeded on `0da0c02`, branch `lean`; reports no `sorry`, and "No placeholders found; every audited declaration uses only the standard axioms."; its axiom lines are identical to `evidence/lean-axioms.txt`.
- `lean/` in the working tree equals `e20be39`; `lean/ALLOW_SORRY` is absent; the forbidden-word check in `check.sh` finds nothing.
- Every declaration named in the README exists and is in the audit list. Theorem, lemma and table numbers match the PDF. Page references (recovery theorems page 3, proof guide page 8) match. Each `partial` row's "see below" lands on a bullet naming its steps. Relative links resolve, apart from this report, which did not yet exist.

### SHOULD FIX

1. README, *Statement fidelity*: "one (`audit/lean-fidelity.md`) for the results above other than Theorem 6, the non-vacuity examples and the four-step rational calculations" can be read as saying the first audit covered the non-vacuity examples. No audit did: the first audit examined commit `38024aa`, which has no `NonVacuity.lean`; the tails audit covered only the three `Finite*` files; no audit file mentions `NonVacuity` or `signHadamardTwo`. Suggested: name what each audit covered and say that the examples in `NonVacuity.lean` were not part of the audits.
2. ADMISSION.md, *Repository*: stray characters ".0." after the commit hash.

### OPTIONAL

- ADMISSION.md and audit/REVIEW.md say "Cold checks"; plural is right only if more than one check is recorded in this file.
- Lemma 1 is marked "no", although its proof uses an estimate that rests on Theorem 6. This understates coverage, matches the direct-use convention of `audit/lean-fidelity.md` §3b, and can stay.
- README, Theorem 2 bullet: "Lean's statement asserts that $m$ exists" would be clearer as "Lean's statement of Theorem 6 asserts that $m$ exists".

### Dispositions

- SHOULD FIX 1: applied, with a correction to the suggested wording, which said the examples were added after the audits; `NonVacuity.lean` was added on 24 December 2026, before the Theorem 6 audit. The bullet now reads: "Process-separated AI audits did: one (`audit/lean-fidelity.md`) for Proposition 1, Corollary 3 and the steps of Theorem 2 and Lemmas 2, 4 and 5 named above, one (`audit/lean-fidelity-tails.md`) for the four-step rational calculations, and one (`audit/lean-fidelity-theorem6.md`) for Theorem 6 and its definitions. The examples in `NonVacuity.lean` were not part of these audits." The coordinator checked that the first audit names every declaration in those bullets.
- SHOULD FIX 2: applied.
- OPTIONAL 1: not applied; this file records eight checks.
- OPTIONAL 2: not applied, as the auditor advised.
- OPTIONAL 3: applied.

## Earlier checks of this text

Checks 1 to 6 reviewed successive drafts of the same text, written while the formalization was planned for a version 1.1.0. Each compared the draft with the Lean source and the paper. Checks 1, 2, 3 and 5 asked for fixes, and each following draft was revised in response; checks 4 and 6 found nothing to fix. Check 6 reviewed draft 7, which added Theorem 6 after its formalization was completed. When the author decided to include the formalization in version 1.0.0, draft 8 dropped the words "Since version 1.1.0," from the *What is new* paragraph and named the CI run on the Lean sources of this version. Check 7, above, reviewed the text as integrated into the candidate files. The full reports of checks 1 to 6 are kept in the author's working folder.
