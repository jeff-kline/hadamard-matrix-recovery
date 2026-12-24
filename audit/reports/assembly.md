# Assembly audit: hadamard-matrix-recovery v1.0.0 candidate (2026-12-24)

STAGE: PROOF-AUDIT (assembly)

VERDICT: GAP (one minor gap, about the stated range of a hypothesis; the rest of the assembly checks out given the component audits listed under DEPENDENCIES)

CLAIM:
Theorems 1, 2, 3, 5 and 7 and Corollaries 1 and 2 follow from Parts T, C, R, B, F, D, L, A, N, S, V and G as the proof guide (p. 7) says. The constants used downstream match where they are proved. The abstract, introduction, README and Scope section claim no more than the theorems prove.

EVIDENCE:
- **Theorem 1 (erasures, 17/40).**
  - Part F gives p_* ≤ 0.42499, and Part F §4 takes the internal rate p = 84999/200000 = 0.424995.
  - Part B §4 (p > p_*) gives a finite fixed-degree descent to v < 10^-3.
  - The cubic tail of Part R §2 (w ≤ 100 v²) does not depend on p. With s ≤ 2v and e' ≤ (27s²+15s³)/4, (2) gives w ≈ e' ≤ ~27 v².
  - Part R §3 supplies the caps, the enumeration and the n^40 timeout. Part F §4 notes that fixed large degrees only change constants.
  - Part A supplies the correction: error fraction ≤ t^-39, fresh masks, failure ≤ ε(t) uniformly in large n, and the limits are taken in the order t fixed, then n → ∞, then t → ∞.
  - Validation uses the Ó Catháin–Wanless bound of at least n differing cells. Its proof is recalled in Part R §4.
  - Mask budget: 0.424995 + 6/(64·2^22) + 2^-22 = 0.424995 + 2.6e-7 < 0.425. Checked by hand.
  - Both sampling models go through the coupling in Part R §4.
  - Uniformity over H comes from Part C (uniform over H) and Part A (deterministic H).
  - The statement's "β > p_* up to one" matches Part F, "every fixed β > p_*".
- **Theorem 2 (flips).**
  - Core channel: λ = θw is in the posterior-mean form of Part N. E S(X) = E X² = θ²(1−2γ/3) = q. Check for the 10% case: θ = .799, γ = .001 gives q = 956963099/1.5e9.
  - Path: q > q_B. Barrier sets are nested because m_ν ≤ m_B(q) (Part N §4, Jensen), so ν has no barrier, and the descent in Part N §3 reaches v ≤ 10^-3. Variances stay at most v_0 = (1−q)/q < 1, so the singular support satisfies t ≤ u_+ − 1 ≤ 3.
  - Theorem 6 is invoked for raw outputs. Its hypotheses hold: the cell vectors (gauged core X; fallback D_0 = X/q + uniform noise) are i.i.d. and bounded, and the gates are odd entry polynomials and alternating odd products by composition. The operator-norm projection of D is dropped for moments only, which is justified. The constant m = 1 is identified through the ideal comparison of Part C plus the typed extension in Part N (§"Which moment constants occur").
  - Cubic pair: I re-derived the mean 1, the centered terms −(3/2)s(G²−1) − (1/2)s^{3/2}(G³−3G), and the variance (9/2)s² + (3/2)s³ ≤ 24v².
  - Lemma `lines` (fixed t, then n): the average of e_ℓ comes from (bias), since .024^{2^t} beats 2^{-1000 D_*(t+1)²}.
  - Lemma `clip` with B = A and with B = A(j+1): B ≤ C_t log log n holds because 2^J is polylogarithmic. I checked the Lipschitz, size and line-variance hypotheses. In particular the line variance of 2^j Ω∘S(Δ_j) is at most 2^{2j+2−60A−100A(j+1)} ≤ 2^{−40A(j+1)}. I checked these constants of the lemma: 8·10^6·2^{−40B} < η_0/2, the exponent 10^{-6}·64^{l−1}/(64 L² η_0), log(1/η_j) ≤ 16B + 6j, and the thresholds sum to .002.
  - Lemma `cov`: P has constant term 1. I checked this by hand from h_1, h_3, h_5, h_7, h_9 = 1, 3, 12, 55, 273, so (11259 − 3·11382 + 12·4503 − 55·785 + 273·49)/1351 = 1.
    - (V−κ)²/(−4κ) = 0.8706 < .934² = 0.8724.
    - Operator promotion: ‖ΔH^T/n‖_op ≤ O(n^{1/4})·√n/n.
    - E TT^T: I checked the matrix inequality, whose RHS − LHS = (V−κ)(P_0−P_0²+P_2−P_2²) ⪰ 0.
  - Lemma `fall`: the decomposition 1−Ω = P_0⊗· + ·⊗P_1 − P_0·P_1 gives the stated spectral term. The total is (.934+.002)/.995 + .008 = 0.9487 < .955.
  - Margin: −1 + .008 + .955 = −.037 → .025 → .01. Optimization error .0002 gives ‖H−A‖_1 ≤ .02.
  - Competitor direction: ‖d‖_F = 1/√m ≤ √(3/n) gives m ≥ n/3.
  - Unknown rate:
    - The designated grid trial exists because ν ≥ 1−2r_0 > θ/(1−ρ)² for large n, uniformly.
    - The likelihood ratio is O_θ(1).
    - Z_obs is conditionally unbiased; I checked both values u = ±h.
    - Validation error is at most n(n²+1)·exp(−nρ²ν²/24).
  - Every failure event in the designated trial is O(n^-8) or superpolynomially small, so O(n^-6) holds. Conditioning at the Binomial(n², k/n²) mode, which has mass ≥ 1/(n²+1), gives the uniform-count model.
- **Theorem 3.**
  - Parts B, D, F and L. Positivity at p = p_* comes from the attainment argument in Part F §2.
  - D(p) ≥ e(21/25), because the barrier test (1−p)M(a) > e(v) gets stronger as p decreases and e(·) is nondecreasing.
  - a = 1/0.36976366 − 1 − 25/21 = 0.513954 < 0.717² = 0.514089.
  - 0.5752·[1/2 − 0.399·(0.717 − 0.717³/6 + 0.717⁵/40)] = 0.13606 > 0.136.
  - "Regular decision" in Part D (a polynomial that is not identically zero) is equivalent to the no-atom condition in Part L for Part-B programs.
- **Theorem 5.**
  - Bracket for r_B: (1−√.511)/2 = 0.1425785 > .14257 and (1−√.510)/2 = 0.1429285 < .14293.
  - L_B(1/2) ≥ 0.30606008/4 = 0.0765150 > 0.0765, because v = 27/40 remains a barrier at q = 1/2 (m_B decreases in q and v ≤ v_0 = 1).
  - L_ν ≥ 0.36976366/4 > 0.0924.
- **Theorem 7.**
  - Lemma `op`: with m = 14 the failure probability is n^{−6+o(1)}, and I checked v − 2 ≥ b/2.
  - Squared-loss lower bound: the error is relative, (1 − O(n^{-1/25}))·E‖c‖², then the rectangle is dropped.
  - Barrier at q = p + 4p⁴: the difference is 4p⁴ − p·a + O(p⁵) = 3p⁴ + O(p⁵). This needs only a = p³ + O(p⁴).
  - Attainment: p³(1+s_1) = 1 − 2p² + 2p³.
  - Common center: a barrier at p_* (Part F §2) is a barrier at every smaller p, so B_0 = s_*^{-1/2} is absolute.
  - Degree ranges: d log d = o(log n/log log n) when d = o(log n/(log log n)²). The cost exp(O(L log(L/p))) is n^{o(1)} for p ≥ (log n)^{-K}.
- **Corollary 2 (cubic flip).** The word expansion gives constant μ³ and a B-coefficient 2σ − 2σ(μ²+σ²) = 0. I re-derived both.
- **Cross-references.** Every \ref resolves to a \label, and every \cite matches a \bibitem (checked with grep). PDF p. 3 holds Theorems 1–2 and p. 7 holds the proof guide, as the README states.

THE GAP (exact unsupported inference):
- Part G §"Why one cubic captures the leading improvement" (adaptive.tex:96–118) uses the Part F spectral law at v = (1−q)/q → ∞ as p → 0. That law consists of t = (u−1)λ, λ² = 1 − v/u, the support v ≤ u ≤ v+4, the density Im w/(πv) and e(v) = 1 − ∫λ² dμ. Part G uses it to get e(v) = 1 − 1/(1+v) − v^-3 + O(v^-4), and through Part F (3) to run the barrier test.
- Part F states and derives (1) only "For 0<v<2" (main.tex:706).
- The contour argument in Part F already treats v > 1 without using v < 2. The repair is therefore one sentence, but as written the large-v use is outside the stated hypothesis.
- Suggested fix in main.tex:706: replace "For $0<v<2$ put" with "For $v>0$ put". Then add after the contour paragraph: "Nothing in this derivation uses an upper bound on $v$; the numerical checks below use only $v\le(1-p)/p<2$."

COVERAGE:
- Covered: every invocation site in the table below; all constants in item 3 of the brief; the claim statements in the abstract, introduction (pp. 1–6), README and Scope section.
- Not covered:
  - The internals of Parts T and C, Part S (separate audit), and the limit formulas and monotonicity in Parts B, F and N (separate audit).
  - Numerical certificates: bracket.py, channels.py, check.py, descent.py and the values V, κ, 0.36976366, M(a).
  - The internal proofs of Lemma `tilt` and §"Two fitted families" in Part G (exponents R^{-k}).
  - Lemma `clip` §"Combining the bounds", whose constants 2.4, .64, 4.9, .8 I did not re-derive.
  - Part L §3, the Part R/Part V bit-complexity accounting, and the de Klerk–Vallentin SDP application (cited).

DEPENDENCIES:
- Theorem 6 / Proposition 1 (Part S audit). It is used for (bias), Lemma `cov`, the raw norm bounds, and Part G (diagram).
- Part G (diagram) asserts that the constant is C_0^{k+1} with squared-estimate constant one. That is a quantitative reading of Part S's proof, which itself states only a finite C_D. The Part S auditor should confirm that the reductions are loss-free.
- Theorem 4 and the typed extension in Part N §2.
- The Part F/N limit formulas (separate audit).
- The certificates behind p_* ≤ 0.42499, e(21/25) ≥ 0.36976366, and q_B ∈ [.510, .511].
- Cited: de Klerk–Vallentin Theorem 7.1; Boucheron–Lugosi–Massart concentration and Poincaré.

ERRATA:
- E1 (the GAP above): Part F's stated range 0<v<2 versus its use in Part G at large v.
- E2 (README): the Status line contradicts the paper's "Role of AI" and the README's own "Review and corrections" section. See claims finding C1.
- E3 (cosmetic): the running head says "Draft" and the title block "Unpublished draft", while the README says "Release candidate for version 1.0.0". Align these at freeze.

EXPOSURE: The gaps I found are low-severity. The most exposed unverified link is the quantitative Part S constant used in Part G (exp(O(L log(L/p))) and C_0^{k+1}). If it fails, the degree ranges of Theorem 7 shrink. Theorems 1–3 and 5 are unaffected. Theorem 2 depends on Part S only through fixed-size programs.

RESOURCES: I read main.tex in full (1133 lines), flips.tex, squares.tex, adaptive.tex, README.md and PDF pp. 3 and 7. I used grep for refs and cites. I ran no Python or scripts; all arithmetic was done by hand.

## Invocation sites

| Theorem | Invoked result | Hypotheses checked | Status |
|---|---|---|---|
| Thm 1 | Part F Thm (p_* ≤ .42499) | Internal rate 0.424995 lies strictly between p_* and 17/40 | OK |
| Thm 1 | Part B §4 descent (D(p)=0) | Fixed p > p_*; capped programs with successive small exponents; finite fixed degrees | OK |
| Thm 1 | Part R §2 cubic tail | v ≤ 10^-3; w ≤ 100v² holds at any p | OK |
| Thm 1 | Part R §3 implementation | Fixed run; timeout n^40 eventually inactive; Part F remark on large fixed degrees | OK |
| Thm 1 | Part A correction | Warm-start fraction ≤ t^-39 (sign errors ≤ squared error); fresh independent masks; t ≥ 2^22; order t, then n, then t→∞ | OK |
| Thm 1 | Part R §4 validation and coupling | ≥ n differing cells; density 2^-22; budget < 17/40; both sampling models | OK |
| Thm 2 | Thm 5 (q_B) + Part N §3–4 descent | Core channel in posterior-mean form; q > q_B; barrier nesting m_ν ≤ m_B(q); v_0 < 1 | OK |
| Thm 2 | Thm 6 (Part S) | I.i.d. bounded cell vectors; gate class; projection dropped for moments; m = 1 via ideal comparison | OK (depends on Part S audit) |
| Thm 2 | Thm 4 + Part N typed extension | Bounded multipliers; finitely many types per polynomial; uniform over H | OK |
| Thm 2 | Lemma `lines` | t fixed, then n; (bias); dominated sum over j; Poincaré for Q_ℓ | OK |
| Thm 2 | Lemma `clip` (×J+1 uses, plus fallback) | B ∈ [100, C_t log log n]; Lip, Frobenius and line-variance bounds; support ≤ 2^{-16A} n² for the second case | OK |
| Thm 2 | Lemmas `cov`, `fall` | Constants V, κ (script); P(1) = 1; .8706 < .934²; total .9487 < .955 | OK (numerics: script) |
| Thm 2 | Lemma `geom` | Bias O(n^{1/4}) gives O(n^{-1/4}); competitors m ≥ n/3 | OK |
| Thm 2 | de Klerk–Vallentin Thm 7.1 | Rational SDP lift, inner/outer radii | Cited, not re-checked |
| Thm 2 | Uniform-count conditioning | O(n^-6)·(n²+1); k/n² ≤ r_0, so ν ≥ 1−2r_0 | OK |
| Thm 3 | Parts B, D, F, L | Fixed estimator, limit taken before infimum; endpoint attainment; regularity equivalent to no-atom | OK |
| Thm 3 | Part F barrier at v = 21/25 | Monotone in p for p ≤ .42480; a < .717²; 0.13606 > .136 | OK (enclosure: script) |
| Thm 5 | Part N §3–5 | Initial-interval property; barrier at .510, none at .511; 4L ≥ D | OK (certificate: script) |
| Thm 7 | Part S quantitative (diagram) | p-dependent primitives; cost exp(O(L log(L/p))) | Dependency (Part S audit) |
| Thm 7 | Lemma `op` | L = o(log n/log log n); m = 14; v−2 ≥ b/2; mean error | OK |
| Thm 7 | Part F spectral law at v → ∞ | Part F states 0<v<2 only | **GAP (E1)** |
| Thm 7 | Part D two-span bound, Part F endpoint barrier | p ≤ p_*; barrier at p_* carries to smaller p; B_0 absolute | OK |
| Cor 2 | Thm 4 | One Bernoulli array; word expansion | OK |

## Claims consistency (abstract, introduction, README, Scope)

No statement claims a stronger quantifier than the theorems prove. The fixed-H versus uniform-over-H distinction, the independent versus uniform-count models, the fixed rate versus unknown rate, and the order of limits all match. Findings:

**C1 (README Status; must fix).** Current text: "Process-separated AI reviews checked the proofs; no independent human expert has examined them." This conflicts with paper §Role of AI ("The combined proof and the adaptive lower bounds have not had a full independent examination") and with README §Review ("The complete combined proof has not undergone fresh examination"). Replace with:
> Process-separated AI reviews checked earlier drafts, the square expansion (Part S) and the flip argument. The combined proof and the adaptive lower bounds (Part G) have not had a full independent examination, and no independent human expert has examined the proofs.

**C2 (abstract, optional).** Current text: "bounds the Frobenius norm of the bias of a normalized polynomial score". Theorem 6 bounds the bias relative to the score's own scalar, and the README says "mean-one". Replace with:
> A graph expansion bounds the Frobenius norm of the bias of a mean-one polynomial score by $O(n^{1/4})$ at any fixed depth.

**C3 (abstract, optional; omits scope).** Current text: "For erasures, we also prove lower bounds for polynomial scores of growing degree whose coefficients may be chosen after seeing the data." This is not wrong, but Theorem 7 needs $p\le p_*$, slowly growing degree, and spatial coefficients only at readout. Replace with:
> For erasures at densities up to the threshold, we also prove lower bounds for polynomial scores of slowly growing degree whose scalar coefficients, and a final row and column fit, may be chosen after seeing the data.

**C4 (paper header; at freeze).** "Draft" in the running head and "Unpublished draft" in the title block should become the release wording that the README uses.

**Checked and consistent:**
- Abstract: 57.5% and 14.257%; both corruption models; no rate needed; uniform over H; "every fixed rate below the threshold".
- Introduction: the uniqueness citation; √(3/n); O(n^{1/4}); the table.
- p. 3: the remark that Theorem 2 covers 14.257%.
- p. 4: D ≥ .36976366 and L > .136; 23.6% (0.136/0.5752 = 0.2364).
- p. 5: the 0.424995 mask; 480 comparisons; 71 updates.
- README: brackets 57.501–57.520%, 14.257–14.293%, 0.781–0.783; 7.65%; 13.6%; the four pairs below 0.001 (final 304e-6); Part G bullets with ranges and K.
- Scope: p³ + O(p⁴); "do not settle r_B or above".

## Item 5: stated without proof, or proved only elsewhere

- No result depends on an earlier draft. The only occurrences of "draft" are the header, the title block and Role of AI.
- Cited and used: de Klerk–Vallentin Theorem 7.1 (SDP bit complexity); Boucheron–Lugosi–Massart (Gaussian concentration and Poincaré). The Ó Catháin–Wanless bound is used but its proof is recalled.
- Cited for context only, not used: [unique], [kol], [stuck], [geometric].
- Proved by sketch:
  - Part G (diagram): the constant C_0^{k+1} and "squared estimate has constant one" are read off Part S's proof rather than stated there.
  - Part V's "formal singular support in [0,3]" is asserted. It follows from Part F with v < 1, since t ≤ u_+ − 1 ≤ 3.
