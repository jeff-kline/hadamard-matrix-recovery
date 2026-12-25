Verdict: PASS WITH NOTES

The Lean statements pass: every definition and both theorems say what main.tex and the scripts say. The notes are on placement and prose. The erasure tail is also a direct step of **Theorem 3**, and the draft table lists Theorem 3 as "no". The draft also describes the channel tail without "report ignored, observed fraction 0". Both are MUST FIX in the README draft. Lean needs no change.

Scope: commit 6eae832 on the branch `lean-fin`. Files: FiniteDefs.lean, FiniteCheck.lean, FiniteTheorems.lean. I also read main.tex:495–560, 600–760 and 890–1010, the printed theorem numbers (from pdftotext of main.pdf), tailcheck.py, certify.py, channels.py, bracket.py:70–97, and the last lines of bracket.log and channels.log. Route doc R5 §2 and §6 were read after forming the view below.

CI run 51727193163 on `lean-fin` at 6eae832 succeeded. Its log, checked with gh, shows "0 sorry, 0 other". Both theorems depend only on [propext, Classical.choice, Quot.sound], and the run reports "axiom report lines: 82". `decide +kernel` is kernel reduction, not `native_decide`, so it adds no `ofReduceBool` axiom.

I ran nothing: no Lean, no Python. The only arithmetic below is symbolic.

## 1. Definition table

| Lean name | Source (file:line) | Verdict | Notes |
|---|---|---|---|
| `matMomentsRev`, `matMom`, `matMoments` | main.tex:515–516; certify.py:17–19 | EQUAL | The step to k = n+1 sums over u in range n, that is 0 ≤ u ≤ k−2, u even. Since `getD i` gives h_{n−i}, `getD (n−u)` = h_u and `getD (u+1)` = h_{n−1−u} = h_{k−2−u}. That is the paper's sum. `matMom_succ` states it in readable form. `matMoments v (4d+2)` gives h_0..h_{4d+2}, the same 4d+3 entries as the script's `range(1,4*d+3)`. The highest Gram index is (2d+1)+(2d+1) = 4d+2. |
| `gaussMomentsRev`, `gaussMom`, `gaussMoments` | main.tex:532; certify.py:27–29 | EQUAL | The step to k = n+1 adds n·s·m_{n−1} = (k−1)s·m_{k−2}. At n = 0, `getD 1` of [1] is 0, which gives m_1 = 1. Independent check: E R^k = m_{k−1} + √s·E[G R^{k−1}] = m_{k−1} + (k−1)s·m_{k−2} by Stein's identity. |
| `oddPowers d` | main.tex:512 (0 ≤ i ≤ d_m), 614 (R..R^{2k+1}); certify.py:20,30 `range(1,2d+2,2)` | EQUAL | 1, 3, …, 2d+1. There are d+1 powers. d is the degree index: the matrix degree is 2d+1 and the entry degree is 2k+1 (main.tex:188–189). |
| `borderedGram` | main.tex:514, 546; certify.py:7–8 | EQUAL | The index list is `powers ++ [0]` and entry (i,j) is `mom (i+j)`. Exponents 2i+1 and 2j+1 give h_{2(i+j+1)}. ⟨1,z_i⟩ = h_{2i+1} and ⟨1,1⟩ = h_0 = 1. For the Gaussian, E R^{a+b} = m_{a+b}. The unit comes last. |
| `schurStep`, `corner`, `pivots` | certify.py:9–12; main.tex:546 | EQUAL | Each step maps x to x − y·row₀/h₀ on `row.tail`, `top.tail`, as in the script's comprehension. `pivots (d+1)` makes d+1 eliminations on a (d+2)×(d+2) matrix and ends with its 1×1 corner. |
| `residual` | main.tex:546 ("successive Schur complements in the Gram with the unit last"); certify.py:5–14 | EQUAL | The value is the last pivot, 1 − bᵀG⁻¹b, the squared distance from 1 to the span of the powers. The unit is the target, not a spanning vector. This matches e (main.tex:512) and M_k(s) (main.tex:614). The identity "Schur complement = squared residual" is standard linear algebra. The paper names the method but does not prove the identity. Lean does not prove it either (see §3). |
| `PivotsOK` | certify.py:11, 13 | EQUAL | `dropLast` leaves exactly the d+1 pivots used as divisors, so every division in `schurStep` has a positive divisor. Positive pivots are a certificate that the Gram is positive definite (main.tex:518, 546 "positive definite Grams"). The extra condition residual < 1 is automatic, since ⟨1,z_0⟩ = h_1 = 1 ≠ 0. The script checks it too, and it does no harm. |
| `matE` | main.tex:512–516; certify.py:20 | EQUAL | |
| `matT` | main.tex:522 (1); certify.py:22 | EQUAL | t = ve/(v−e). |
| `matS` | main.tex:528 and 612; certify.py:24 | EQUAL | Symbolic check: 1−t = (v−e−ve)/(v−e), so t/(1−t) = ve/(v−e−ve) = (1/e − 1/v − 1)⁻¹. This is s_d(v) as defined at main.tex:612. |
| `scalE` | main.tex:532 (e′ = (1−p)e_s), 618; certify.py:30 | EQUAL | At p = 0 it is M_k(s) itself, which the channel tail uses. |
| `scalW` | main.tex:534 (2), 616 (w_k(s,p)); certify.py:32 | EQUAL | This is (1) with v → s and e → e′, the same algebra as for `matS`. It equals w_k(s,p) at main.tex:616. |
| `gridUp` | main.tex:546 (⌈10⁶w⌉/10⁶); certify.py:42; tailcheck.py:8; channels.py:78 with Q = 10⁶ (bracket.py:5) | EQUAL | Rounding is upward, applied once to the exact w, at the same point as in the scripts. `le_gridUp` is proved. |
| `MatStepOK` | main.tex:520 (hypothesis 0 < e < v/(1+v)); certify.py:21, 23 | EQUAL | With 0 < e < v, t < 1 ⇔ ve < v−e ⇔ e < v/(1+v). So the Lean conjunction is exactly the hypothesis of (1). It also makes v−e > 0, 1−t > 0 and s > 0, so no division in Lean silently returns 0. |
| `ScalStepOK` | certify.py:31; main.tex:520 with v → s | EQUAL | 0 < e′ < s/(1+s) is the hypothesis of (1) for the scalar step. It gives 1/e′ − 1 − 1/s > 0, hence w > 0 and no division by zero. main.tex:536 states the weaker e′ ≤ (1−p)s/(1+s). The strict version that Lean checks is the one (1) needs. |
| `TailStep` | main.tex:746, 1007; tailcheck.py:6–9; channels.py:77–79 | EQUAL | It checks w ≤ v′, v′ = gridUp w and v′ < v, as the scripts assert. w ≤ v′ is the conjunct the barrier argument uses. The other two are redundant but match the scripts. `tailStep_of_check` proves TailStep from the boolean check. The check reads w's ceiling from the two bounds V−1 < 10⁶w ≤ V, which `Int.ceil_eq_iff` makes exact. |

No off-by-one, wrong moment index, sign error, wrong transfer formula or misplaced rounding was found. Every pivot condition is the one (1) or the Gram nonsingularity needs, and every divisor is checked to be positive.

## 2. Theorem table

| Lean name | Source (file:line) | Verdict | Notes |
|---|---|---|---|
| `tail_erasure` | main.tex:746 ("From 1/4 use d=3,k=1 … 152530,58511,8786,200"), with p = 42499/100000 from main.tex:745; tailcheck.py:3–9 | EQUAL | Start 1/4. The values are 152530, 58511, 8786 and 200 millionths. d = 3 is the matrix degree index (degree 7) and k = 1 the entry degree index (degree 3), as at main.tex:188–189 and 610–616. In Lean, dm = 3 and ds = 1. The extra conjunct 200/10⁶ ≤ 1/1000 matches "The cubic tail in Part R now converges to zero" (main.tex:746), whose hypothesis is 0 < v ≤ 1/1000 (main.tex:548). tailcheck.py does not assert it; Lean adds it from the paper. |
| `tail_channels` | main.tex:1007 ("Starting again at 0.21, ignore Z … d=k=3 … observed fraction to zero … 153091,56542,2268,1"); channels.py:72–81 | EQUAL | Start 21/100, p = 0 and dm = ds = 3. Setting p = 0 in `scalE` gives M_3(s): odd powers of R only, with Z ignored. This is the paper's "ignore Z" case. It upper bounds w_{ν,3}, because m_{ν,3}(s) ≤ M_3(s) (main.tex:927–930). The values are 153091, 56542, 2268 and 1 millionths. The conjunct 1/10⁶ ≤ 1/1000 is channels.py:81 and "The cubic tail of Part R applies" (main.tex:1007). The tail does not depend on q. |

Both theorems leave two facts unchecked: 201570/10⁶ < 1/4, which bracket.log reports, and 205890/10⁶ < 21/100, which channels.py:75 asserts. The docstring in FiniteTheorems.lean says the start values come from the descents and the monotonicity argument. Nothing in the theorems is vacuous: every conjunct is a closed rational fact.

## 3. Meaning: what Lean takes from the paper

Lean computes the Schur value and calls it `residual`. Lean does not prove that this value is a projection residual, or that s and w are minimum variances.

- The paper states the method at main.tex:546 ("computed by successive Schur complements in the Gram with the unit last"). It does not prove that the Schur value equals 1 − bᵀG⁻¹b, the squared distance. This is a standard identity (block LDLᵀ), and it is safe to take as known.
- The paper does prove what the distances mean. The Gram formulas are at main.tex:514–518. Identity (1) and its least-norm reading are at 520–524. The scalar projection is at 532–536. s_d and w_k are the minimum variances by main.tex:612–618.

For **each** tail, Lean takes from the paper:
1. That the bordered Gram entries are the inner products of the projection problem: matrix Wick moments at main.tex:514–518, Gaussian moments at 532.
2. That the Schur value is the squared projection residual (standard, see above).
3. That s_d(v) and w_k(s,p), or w_{ν,k}, are attainable next variances, so that W_p(g) ≤ w_k(s_d(g),p) (main.tex:612–618 and 748; for channels, 927–936 and 989).
4. Monotonicity of W_p or W_ν in v and of the scalar maps in s (main.tex:742, 934). This lets the tail start at 1/4 or 0.21, above where the long descent ends.
5. The barrier argument that turns the upper iterates into the threshold bound (main.tex:748 and 1007).
6. The cubic tail of Part R, which takes any 0 < v ≤ 1/1000 to zero (main.tex:548). Lean checks only that the last value lies in its range.
7. The 480-step and 311-step enclosure descents (bracket.py/bracket.log, channels.py/channels.log), with their spectral and Simpson enclosures.

For the **channel** tail only, Lean also takes item 8: dropping Z and setting p = 0 gives an upper bound, because m_{ν,k}(s) ≤ M_k(s) (main.tex:927–930, 1007).

## 4. Placement table

Printed numbers (pdftotext): Theorem 1 is Random erasures, Theorem 3 Optimal errors (0.42480 ≤ p_* ≤ 0.42499), and Theorem 5 Comparison of channels (0.510 ≤ q_B ≤ 0.511).

| Numbered result | Uses which tail | Cell verdict |
|---|---|---|
| Theorem 3 | Erasure tail, **directly**. Its stated upper bound p_* ≤ 0.42499 is proved in Part F at main.tex:746–748 ("Thus p_* ≤ 0.42499 by (1) of Part B"). The tail is checked at exactly p = 42499/100000, d = 3, k = 1, from 1/4, as the proof uses it. | "partial: the four exact rational steps that end the finite descent" is correct. The draft's "no" is **wrong** (MUST FIX 1). |
| Theorem 1 | Erasure tail, through the same Part F theorem (main.tex:692–698). Its density 17/40 needs p_* ≤ 0.42499 < 0.425. The general clause "β > p_*" does not use the tail. The proof never runs the tail at 0.424995 or at 17/40. It uses the tail only at the test rate 0.42499, which Lean checks. | "partial: …" is correct. |
| Theorem 5 | Channel tail, **directly**. It proves q_B ≤ 0.511 at main.tex:1007. The tail ignores Z and sets p = 0 with d = k = 3 from 0.21, exactly as the proof states. Its values do not depend on q, so it is checked in full generality. | "partial: …" is correct. |
| Theorem 2 | The statement does not use either tail. The remark after it, .14257 < r_B, uses Theorem 5's q_B ≤ .511. | No change. |

"End the descent" is slightly loose: the cubic tail of Part R continues the descent after the four steps. "End the finite descent" is exact.

## 5. Numbers check of the draft bullet (README §C, "**Theorems 1 and 5.**")

| Item | Paper | Verdict |
|---|---|---|
| 480 steps | main.tex:745 "Each of 480 transitions"; bracket.log "PASS 480 201570" | correct |
| 311 steps | main.tex:997 (table), 1007; channels.py:70; channels.log "PASS 311 205890" | correct |
| v = 1/4 | main.tex:746 | correct |
| v = .21 | main.tex:1007 | correct |
| p = 42499/100000 | main.tex:745 | correct. It is the upper test rate, not Theorem 1's density 17/40. The bullet should say so, or a reader will be puzzled (SHOULD FIX 2). |
| "at the binary symmetric channel's threshold test" | main.tex:1007: after the q = 0.511 descent, "ignore Z … setting the observed fraction to zero" | **incomplete**. The four steps never use the binary symmetric channel: the report is ignored and p = 0, which is what `TailStep 0 3 3` states. MUST FIX 2. |
| "degrees d = 3, k = 1" and "degrees d = k = 3" | d and k are degree indices (degrees 2d+1 and 2k+1; main.tex:188–189, 546 "d_m=12,d_s=3 (degrees 25 and 7)") | loose: the degrees are 7 and 3, and 7 and 7. SHOULD FIX 1. |
| 152530, 58511, 8786, 200 millionths | main.tex:746 | correct |
| 153091, 56542, 2268, 1 millionths | main.tex:1007 | correct |
| "checks that the transfer … is at most the next value after rounding up to millionths, and … that the values decrease" | TailStep | correct. It omits the ≤ 1/1000 check (SHOULD FIX 3). |
| "It takes from the paper that these residuals are the minimum variances" | — | imprecise. The residuals are squared projection residuals, and the transfers s and w are the minimum variances. The list also omits the barrier argument, the cubic tail and, for Theorem 5, the step that ignores Z (SHOULD FIX 3). |

## MUST FIX

**MUST FIX 1: Theorem 3 placement (README §C table, the summary sentence, the bullet, and the draft header note).** The erasure tail is a direct step of the proof of Theorem 3's stated bound p_* ≤ 0.42499.

- Table row: replace `| Theorems 1 and 5 | yes | partial: the four exact rational steps that end the descent (see below) |` with
  `| Theorems 1, 3 and 5 | yes | partial: the four exact rational steps that end the finite descent (see below) |`
- Table row: replace `| Theorems 3 and 4; Corollaries 1 and 2; Lemmas 1, 3 and 7 | yes | no |` with
  `| Theorem 4; Corollaries 1 and 2; Lemmas 1, 3 and 7 | yes | no |`
- Summary paragraph (draft line 32): replace "the exact arithmetic that ends the descents for Theorems 1 and 5" with "the exact arithmetic that ends the finite descents for Theorems 1, 3 and 5".
- Bullet lead: replace "**Theorems 1 and 5.**" with "**Theorems 1, 3 and 5.**".
- Any parallel table in the paper's planned `\section*{Formal verification}` (draft §D) needs the same change. I did not audit §D.

**MUST FIX 2: the channel tail's case (bullet).** Replace "For Theorem 5 they start at $v=.21$, at the binary symmetric channel's threshold test with degrees $d=k=3$, and give" with
"For Theorem 5, at the upper test $q=.511$ of the binary symmetric channel, they start at $v=.21$, ignore the report and set the observed fraction to $0$, with degree indices $d=k=3$ (degrees 7 and 7), and give".

## SHOULD FIX

**SHOULD FIX 1: degree indices.** Replace "and degrees $d=3$, $k=1$," with "and degree indices $d=3$, $k=1$ (matrix degree 7, entry degree 3),". MUST FIX 2 already covers the second instance.

**SHOULD FIX 2: the erasure tail's place in the proof.** Replace "For Theorem 1 the steps start at $v=1/4$, with observed fraction $p=42499/100000$" with
"For Theorems 1 and 3 the steps prove $p_*\le.42499$, which gives Theorem 1 its density $17/40$. They start at $v=1/4$, with observed fraction $p=42499/100000$".

**SHOULD FIX 3: what Lean checks and what it takes.** Replace the last two sentences of the bullet, from "At each step Lean computes" to the end, with:
"At each step Lean computes the moments and Gram matrices from their recursions and eliminates exactly to the last Schur complement. It checks that the pivots are positive and that the hypotheses of the transfer formulas hold. It checks that the transfer is at most the next value, which is that transfer rounded up to millionths, and that the values decrease. It also checks that the last value is at most $1/1000$, where the cubic tail of Part R takes over. Lean takes the rest from the paper: that the last Schur complement is the squared projection residual and that the transfers are attainable next variances; for Theorem 5, that ignoring the report gives an upper bound; the monotonicity that lets the four steps start above where the longer descent ends; the barrier argument; and the cubic tail. The 480 and 311 steps of the longer descents, and their spectral enclosures, are not checked."

**SHOULD FIX 4: the draft header (line 9).** Replace "the rows for Theorems 1 and 5 are provisional" with "the rows for Theorems 1, 3 and 5 are provisional".

## OPTIONAL (Lean; no change needed)

- Each theorem could add the start inequality as a final conjunct: `(201570 / 10 ^ 6 : ℚ) < 1 / 4` for the erasure tail and `(205890 / 10 ^ 6 : ℚ) < 21 / 100` for the channel tail. Both are trivial, and the docstring already says the starts come from the descents.
- The docstring of `ScalStepOK` could also cite main.tex:520, the hypothesis of (1) with v → s, next to certify.py:31.
- The route document (§6) names only Theorems 1 and 5, and says "5×5 and 3×3 Grams". The channel tail uses two 5×5 Grams. Neither point affects the Lean.

## Note on this copy

This report was written in the release workspace on 25 December 2026 and copied here unchanged, apart from one scratch directory name. The "draft" it cites is a draft of the reader-facing Lean text; its fixes were applied in later drafts, and the text as released was checked separately (audit/lean-prose-check.md). The route document it mentions is a private planning note.
