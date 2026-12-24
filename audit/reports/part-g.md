# Part G proof audit (theory only)

STAGE: PROOF-AUDIT

VERDICT: VERIFIED

CLAIM: Theorem 7 ("Adaptive polynomial scores", `\label{lower}`, paper/adaptive.tex:15-24). The bounds hold with probability → 1, uniformly in H and in (log n)^{-K} ≤ p ≤ p_*. They hold simultaneously for all uncapped programs built from linear combinations, mask restrictions, odd entrywise products and normalized alternating odd matrix products. Scalar weights and programs may depend on the data, and the readout uses row-plus-column coefficients.
(1) For d = o(log n/log log n), the squared error per cell is ≥ D(p) − O(n^{-c}). As p → 0 with d ≥ 4, the realized infimum is 1 − p − p³ + O(p⁴).
(2) For 1 ≤ d = o(log n/(log log n)²), every sign decision (one global sign on ties, observed cells filled correctly) is wrong on ≥ e^{-Cd} n² cells.

EVIDENCE: I re-derived every step of adaptive.tex by hand (no computation). The independent checks were:
- **Exact realization.** The products satisfy ⋆-associativity, (P⋆Q)* = Q*⋆P*, and X1X2ᵀX3/n = X1⋆X2*⋆X3. I re-derived the disjoint-pair expansion.
- **Quantitative diagram constant.** The telescoping identity b1(1+b2)(1+b3)+b2(1+b3)+b3 = ∏(1+b)−1, together with the entry factor, gives 1+b_new ≤ ∏(1+b). The cut tree has at most 3k+1 leaves, each with b ≤ 1. Hence ‖E_f‖_F ≤ (2^{3k+1}−1)n^{1/4}, i.e. C_0 = 8 works.
- **Lemma op.**
  - Expansion of tr((AAᵀ)²) as 4-cycles; centering kills isolated positions.
  - Relax-then-glue: summing over the diagonal set is at most summing over all 2b pin variables. Gluing at whole corners preserves link connectivity. The pinned bound |f| ≤ 1 gives a total sum ≤ n².
  - The Finner/Hölder step: each variable lies in at most two kernels.
  - Edge count v−2 ≥ b/2, checked for b = 2, 3 and b ≥ 4. Total n^{-Σb/4} = n^{-m}.
  - Markov with m = 14 gives n^{-6+o(1)}.
  - Coefficient cost: exp{O(L log log n)} = n^{o(1)}.
- **Line consequences.** Discarded fraction n^{-2/7+1/10+o(1)} ≤ n^{-1/6}.
- **Squared loss.** The mixed term vanishes up to the operator discrepancy because v is centered. The relative error form handles unbounded coefficients.
- **Sparse expansion.**
  - Moments: E t² = h₂ = 1+v, E tλ = h₁ = 1, E λ² = 1−e.
  - Recomputed h₄ = 1+4v+2v² and h₆ = 1+9v+15v²+5v³, so the leading moments are 1, 2, 5 and 4−8+5 = 1.
  - a(v) = v^{-3}+O(v^{-4}).
  - e(v) = (1−q)/(1+(1−q)a) holds exactly.
  - The difference is (q−p) − p·a + O(p⁵) = 4p⁴ − p⁴ = 3p⁴.
- **Attainment.**
  - Re-expanded y = (2+2v)x − xx*x = 1 − √v c* − v(c*c+cc+cc*) − v^{3/2}cc*c, which has variance v+3v²+v³.
  - p³(1+s₁) = 1−2p²+2p³.
- **Common centre.** Riesz representation from |Σt m| ≤ s_*^{-1/2}‖Σt b‖. The barrier at p_* persists for p < p_* because w_k increases as p decreases.
- **Lemma tilt.**
  - Taylor/Cauchy–Schwarz bound on ‖T−R‖₂.
  - Pointwise Hermite bound on D.
  - Positivity of R in both argument ranges (integral remainder).
  - For z > M, (1+z)^k/(z/2)^M decreases (k < M). So the z = M case, (C/√M)^M(1+M)^k, dominates, and |D| ≤ R/2.
  - Group/rotation construction: weighted degree O(d log 2d), Σk_j ≤ 2d.
- **Sign constants.** All re-derived:
  - R^{-2}, R^{-2}/3, R^{-8}, R^{-6} (≥ 0.23R^{-5});
  - R^{16}, R^{13} vs R^{11}, R^{-39}, R^{-59};
  - (2R)^{-1}, 32R^{65}, R^{-34}/16 ≥ R^{-37}, R^{-38};
  - R^{-72.3}/3.18 > R^{-80} > R^{-100}.
  - Tie case: each sign has 1/2 ± O(n^{-1/2}) of H, and the error fraction is ≥ 0.07.

COVERAGE: every step that the brief listed (table below), plus the Gaussian-feature space, the moments of G, the line bounds (g-lines) and the uniform-model conditioning.

DEPENDENCIES (used, not re-audited):
- Part S Prop. 1: treated as verified. I checked only the quantitative extension C_D ≤ C_0^{2(k+1)} against its proof structure.
- Part C: associativity of the formal word algebra, the general entry/matrix rules, and Theorem joint.
- Part V §raw method: identifies the diagram constants with the formal means.
- Part B: (2), monotonicity of w_k and s_d, the two-span induction.
- Part D: D(p) = e(b); the missing-branch score is an odd polynomial in the pure-A generators.
- Part F: (1) the spectral law for v > 1, the barrier criterion (3), and endpoint attainment at p_*.
- Part R: the cubic candidate and the pure-A channel 1+√s G.
- Standard identity mmse = 1 − E tanh²(a+√a G).

ERRATA (none affects the conclusions):
1. **Identification of constants (adaptive.tex:54).** The step cites Part V §raw. That section states (flips.tex:13) that it "only uses the ideal rules for the single-input spectral and scalar steps below". Part G applies the method to multi-input products of labels. The method is general: subpower norms come from Theorem mom for any fixed program, and Part C's general rules give the ideal step. Add one sentence saying this.
2. **Lemma tilt, z > M range (adaptive.tex:168).** State that (1+z)^k/(z/2)^M decreases for z > M. That reduces the tail to the displayed z = M bound.
3. **Bayes bound (adaptive.tex:112).** "M ≥ 1−a−a² by |tanh z| ≤ |z|" needs M = 1 − E tanh²(a+√aG) (Nishimori). State it.
4. **Lemma op (adaptive.tex:57).** "Through weight L" is ambiguous between per-label and total weight. Either reading works; the cost factor uses total weight.
5. **Uniform model (adaptive.tex:79).** "Costs O(n²) in probability" means a multiplicative factor n²+1 on the failure probability. As written it reads as additive.
6. **Notation overloads.**
   - v: variance; column coefficients; number of formal variables in Lemma op.
   - a: precision; centre vector; diagram constant.
   - M: Bayes error; second-moment matrix; Taylor order.
   - R: Taylor polynomial; e^{C₇d}.
   - F: test array; feature vector.
   - B: X/p; B atoms.
   Rename in §sign.
7. **Diagram constant (eq. diagram).** C_0 = 8 suffices (2^{3k+1}−1 ≤ 8^{k+1}). The text could say so.
8. **Line 82.** "Fourth moments ... have at most this size": "this size" means n^{o(1)}. Say so.

EXPOSURE:
- **Abstract.** "Lower bounds for polynomial scores of growing degree whose coefficients may be chosen after seeing the data" is broader than Theorem 7. The theorem excludes:
  - general tensor contractions and internal spatial coefficients (adaptive.tex:13);
  - caps and truncations;
  - densities outside [(log n)^{-K}, p_*].
  Readers from the low-degree-polynomial literature will read "polynomial scores of growing degree" as the general low-degree class. Suggest "polynomial scores built from the same entrywise and matrix products". The abstract also does not say what is bounded (squared error, and the error count of direct rounding).
- **Introduction.** The paragraph at main.tex:171-172 matches Theorem 7: class, range, d regimes, sparse asymptotics, "direct rounding", open correction. Its "D(p) − o(1)" is weaker than the theorem's O(n^{-c}), which is consistent. The phrase at main.tex:95, "help explain the difficulty of recovering from a vanishing observation density", is acceptable. The density O(1/log n) of [unique] lies inside the range p ≥ (log n)^{-K}.

RESOURCES: read paper/adaptive.tex (all), paper/squares.tex (all), main.tex 55-259 (abstract, intro, theorems, guide), 492-560 (Part R), 578-815 (Parts B, F, D), flips.tex 1-14 (Part V §raw). No scripts, Python or numerics were run.

## Per-step table

| step | location | status | note |
|---|---|---|---|
| Model, degree counting, scope sentence | adaptive.tex:5-13 | checked | Class = Part B gates, uncapped, plus row+column readout. Exclusions stated. Caps also excluded ("raw products"). |
| Theorem 7 statement vs proof | adaptive.tex:15-24 | checked | c = 1/25 from §g-loss. C absolute; it depends only on B_0 and on hypercontractivity constants, not on K. |
| Label system and weights | adaptive.tex:28 | checked | Matches the Part B basis: unit, positive B atoms, A words. |
| Exact realization (•, ⋆, *, string recursion) | adaptive.tex:32-38 | checked | Re-derived associativity, the adjoint rule, X1X2ᵀX3/n = X1⋆X2*⋆X3 and the disjoint-pair formula. The homomorphism property uses associativity of Part C's formal algebra (dependency). Hermite and two-point identities are exact polynomial identities. |
| Quantitative diagram bound (diagram) | adaptive.tex:41-46 | checked | Telescoping gives 1+b_new ≤ ∏(1+b). Leaves ≤ 3k+1, each b ≤ 1 (squared estimate constant 1, or just pins). Averaging reductions contract and the other reductions are exact, so C_0 = 8. The pinned-sum ≤ n² bound follows from |f| ≤ 1 at any corner. |
| Coefficient cost exp{O((L+1)log((L+2)/p))} | adaptive.tex:48-52 | checked | Tree count C^{L+1}; Hermite pairings, Bell numbers and cumulants each ≤ (CL)^{CL}(C/p)^{O(L)}. This is n^{o(1)} for L = o(log n/log log n) and p ≥ (log n)^{-K}. |
| Identification m = μ | adaptive.tex:54 | checked | Both sides depend only on (expression, p), so a pointwise limit n → ∞ suffices and no uniform rate is needed. Cites Part V §raw beyond its stated single-input scope (erratum 1); the method extends. |
| Lemma op: 4-cycle expansion, cumulants, centering | adaptive.tex:64-68 | checked | Isolated positions cancel; components are connected diagrams via whole-corner block identifications. |
| Lemma op: relax-and-glue, E_av K² ≤ n^{2−v} | adaptive.tex:70-74 | checked | Diagonal sum ≤ full sum of squares. Gluing at pins is a whole-corner identification, so links stay connected. Indicators become identifications without multiplicity. Bound n²/n^v. |
| Lemma op: Cauchy–Schwarz and v−2 ≥ b/2 | adaptive.tex:76 | checked | Each variable lies in ≤ 2 kernels (Finner). Edge cases b = 2 (v ≥ 3), b = 3 (v ≥ 4), b ≥ 4 (v ≥ b). Σb = 4m gives n^{-m}. Markov m = 14 gives n^{-6+o(1)}; union bound; mean error n^{-3/4+o(1)}. |
| Uniform-model conditioning | adaptive.tex:79 | checked | Mode mass ≥ 1/(n²+1); adjacent ratio 1 − O(1/(pn²)). Failure O(n^{-1}). Wording: erratum 5. |
| Line consequences | adaptive.tex:82 | checked | RMS of row means ≤ ‖E‖_op/n; discarded fraction ≤ n^{-0.186+o(1)}; restriction error n^{-1/12+o(1)}; compression to subrectangles. |
| Squared loss after centering | adaptive.tex:85-93 | checked | c_ij = u_i+v_j, and each c_ij is a formal observable minus the unit, so ‖c_ij‖² ≥ e(b) = D(p) by Part B (2) and Part D. Centering v kills the formal mixed term. Operator discrepancy n^{-1/7+o(1)}. The relative-error form is uniform in unbounded coefficients. |
| Sparse expansion a(v) = v^{-3}+O(v^{-4}) | adaptive.tex:96-110 | checked | Support u ∈ [v, u_+] ⊂ [v, v+4] for v > 1. The identity E(λ − t/(v+1))² = 1−e−1/(v+1), x² = u−v+O(1/v), h₂, h₄, h₆ and the combination 4−8+5 = 1 were all recomputed. |
| Barrier gap 3p⁴ | adaptive.tex:112-118 | checked | e(v) = (1−q)/(1+(1−q)a) exactly. Difference = 4p⁴ − p·a + O(p⁵) = 3p⁴ + O(p⁵); only the leading order of a matters. The W_p denominator is positive. D ≥ e(v) = 1−p−p³+O(p⁴). Erratum 3 (Nishimori identity). |
| Attainment 1−p−p³ | adaptive.tex:120-126 | checked | Cubic re-expanded: variance v+3v²+v³, pure A. p³(1+s₁) = 1−2p²+2p³. Degree 4. Transfer error poly(1/p)·n^{-1/7}. |
| Gaussian feature space on missing cells | adaptive.tex:129 | checked | Weighted degree ≤ d, dimension ≤ C^d. Exact evaluation at realized A features (ξ constant on missing cells). |
| Common centre (odd) | adaptive.tex:132-141 | checked | Missing scores are odd polynomials in the generators m_l + b_l·Z (Part D). The functional bound comes from the A-span variance ≥ s_* and gives a Riesz vector with ‖a‖ ≤ s_*^{-1/2}. The barrier at p_* (Part F attainment) persists for p < p_* (w_k increases as p decreases, v ≤ v₀(p)). |
| Lemma tilt: 1-D construction and moment identity | adaptive.tex:154 | checked | R+D reproduces E[T·Q] for deg Q ≤ k. |
| Lemma tilt: tail positivity | adaptive.tex:156-168 | checked | ‖T−R‖₂ ≤ (C|b|/√M)^{M+1}; |D| ≤ (C/√M)^M(1+z)^k. R ≥ e^{-B₀²/2−M} for z ≤ M; for z > M, R ≥ c(z/2)^M/M! via the integral remainder on s ≤ 1. The z > M range is handled by monotonicity (erratum 2). R+D ≥ e^{-Ck}. L⁸ bound O(1) per factor. |
| Lemma tilt: grouping by weight | adaptive.tex:170 | checked | Group-j degree ≤ ⌊d/2^j⌋. Rotation preserves degree. Weighted degree O(d log 2d); Σk_j ≤ 2d. |
| Moments of G | adaptive.tex:174-178 | checked | E G = 0 by (odd) and the symmetry of Z. e^{-Cd} ⪯ M ⪯ e^{Cd} by W ≥ e^{-Cd}, Hölder and hypercontractivity. E‖G‖⁴ ≤ e^{Cd}. |
| Labels of G, weight O(d log d), mass n^{o(1)} | adaptive.tex:180 | checked | Products of 4 G components carry a single selector (0/1). Weight O(d log d) = o(log n/log log n) exactly when d = o(log n/(log log n)²). |
| Line bounds (g-lines) | adaptive.tex:181-186 | checked | n^{-1/20+o(1)} ≤ n^{-1/30}; R = n^{o(1)}; global discrepancy n^{1−1/7+o(1)} ≤ n^{1−1/8}. |
| (many): R^{-6} fraction | adaptive.tex:189-193 | checked | Hölder gives R^{-2}; (−Y)₊ ≥ R^{-2}/3; tail R^{-8}; fraction ≥ 0.23R^{-5} ≥ R^{-6}; uniform in z. |
| Deletion, zero-score/tie case | adaptive.tex:195-199 | checked | Discarded fraction ≤ R^{-80}+n^{-1/6}. Tie case: H balance by the operator norm gives error ≥ 0.07. |
| ‖u_i‖, ‖v_j‖ ≤ R^{16} | adaptive.tex:201 | checked | −R^{13} + R^{11} < 0 on > R^{-20} of a retained line, a contradiction. |
| Final Hölder chain | adaptive.tex:203-209 | checked | Restriction errors R^{-39}, R^{-59}; E T² ≥ (2R)^{-1}; E T⁴ ≤ 32R^{65}; E|T| ≥ R^{-37}; (−T)₊ ≥ R^{-38}; negative fraction > R^{-80}, which contradicts R^{-100}. |
| Degree bookkeeping | throughout | checked | (1) L = d (+1 for overwrite); (2) L = O(d log d). Both are o(log n/log log n); R^{100} = n^{o(1)}. |
| Abstract vs Theorem 7 | main.tex:63 | checked | Consistent, but broader than the theorem's class (EXPOSURE). |
| Introduction vs Theorem 7 | main.tex:95, 171-172 | checked | Matches: range, regimes, sparse asymptotics, direct rounding only. |
| Part S Prop. 1 itself | squares.tex | not covered | Treated as verified per the brief; only the quantitative extension was checked. |
| Part C algebra, Part V raw method, Part F spectral law and attainment | main.tex, flips.tex | not covered | Dependencies used as stated; not re-audited here. |
