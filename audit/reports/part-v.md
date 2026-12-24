STAGE: PROOF-AUDIT
VERDICT: VERIFIED (within the coverage below; no gap found; four wording errata)

CLAIM:
Theorem 2 (thm:main, main.tex:118–129). One randomized polynomial bit-time algorithm, given only Y, recovers every H in H_n with probability 1−o(1). This holds uniformly over (a) independent flips at any rate r ≤ r_0 and (b) a uniform flip set of any size k ≤ r_0 n^2, for every fixed r_0 < r_B = (1−√q_B)/2. The proof is Part V (flips.tex). It rests on the uncapped-raw ↔ formal identification at flips.tex:5–13, on Theorem mom (Part S), on Parts C/T, and on the typed extension (Part N §2).

EVIDENCE:
I derived every inference of Part V by hand from the TeX. The hand checks are listed below. Nothing was executed.
- **Uncapped identification (flips.tex:5–13).**
  - Max norm: uniform entry moments plus a union bound.
  - Op norm: (1/n)tr((YY^T/n)^l) is exactly the cell average of Y∘[Y(Y^TY/n)^{l−1}]. That average is a same-cell polynomial in gauged entries, so Theorem mom bounds its expectation. Markov's inequality then gives P(‖Y‖_op/√n > n^δ) ≤ n·C_l·n^{−2lδ} → 0 once l > 1/(2δ).
  - Telescoping: entry gates cost the max norms of the inputs. Matrix gates cost op/√n of the factors times the Frobenius difference. Each step therefore multiplies the raw–ideal discrepancy by n^{O(δ)} and adds the Part C negative-power error. The base X/q is exactly ideal.
  - Uniform integrability: (avg f)^2 ≤ avg f^2, and M_l^2 ≤ M_{2l} for normalized spectral moments. So expected limits equal formal ones, and the constant m in Theorem mom is the formal mean.
- **Threshold path (flips.tex:16–31).**
  - Channel algebra: E S(X) = θ^2(1−2γ/3) = q, entry second moment q, and P(correct | w) = (1+θw)/2. So this is Part N's posterior-mean model with λ = θw.
  - Gaussian representation: the continuous density is ≥ γ(1−θ)/(2θ) on [−θ,θ] and the atoms sit only at ±θ. So Q∘Φ is Lipschitz.
  - Parameter room: θ ∈ (√q_B, 1−2r_0) is nonempty exactly when r_0 < r_B.
  - No barrier for this channel: m_ν ≤ m_{B(q)} (Part N (2)), so a barrier for ν would be a barrier for B(q). That contradicts q > q_B.
  - Hence W_ν(v) < v on [10^{-3}, v_0]. Compactness gives a finite pair path. It uses only single-input spectral steps and odd scalar steps in (R, X), which are exactly the Part B/N formal transfers. So the path stays inside the covered class.
  - Rationality of the Gram entries, means and constraint columns checked, including E[(R−1)R^a] = m_{a+1} − m_a.
  - Cubic tail: the scalar expansion ½((3+3s)R − R^3) = 1 − (3/2)s He_2(G) − ½ s^{3/2} He_3(G) checked. Then v_next = 4.5s^2 + 1.5s^3 ≤ 24v^2, and 24v_t ≤ (24v_0)^{2^t}.
- **Truncation (flips.tex:55–62).**
  - (lip): O(t+1) gates, each with Lipschitz constant ≤ C·R_j^{d−1}; (t+j)(t+1) ≤ (t+1)^2(j+1).
  - Polylog level J: the truncated surrogate's Lipschitz constant is ≤ C_t K^{m(d−1)}, which is ≤ C_t(2+log n)^{(b+1)(m+1)(d+1)} when K = (2+log n)^b.
  - Coordinate deviation is L(2+log n). Bilinear tests on 9^n × 9^n nets at √n·L(2+log n) fail with probability exp(−n(2+log n)^2/2)·81^n. Means move by at most poly(n) × (superpolynomially small).
  - The recursion b ↦ (b+1)(m+1)(d+1)+3 dominates the new level. The final exponent is finite for fixed t.
- **Lemma lines.** Checked: hybrid telescoping with deterministic downstream Lipschitz constants 2^{O((t+1)(t+j+1))}; intrinsic clipping costs → 0 for spectral gates (support ⊂ [0, 1+2√v] ⊂ [0,3] < 2^t) and → C·exp(−c4^{t+j}) for scalar gates; the uniform-in-n majorant C_{t,B}2^{−Bj} that justifies passing the limit through the sum; domination of 2^{100A(j+1)+1001A} by exp(−c4^{t+j−1}) as t grows; and Poincaré plus concentration for Q_ℓ, with q_ℓ − EQ_ℓ ≤ sd.
- **Lemma geom.** Checked: C = (√n I − AU^T)/‖H−A‖_1; tr C = 1/√n; S(Qd)U^T = C^T; ‖d+Qd‖_F ≤ tr(C+C^T) = 2/√n; |⟨d,Qd⟩| ≤ 1/n, which gives ‖d‖_F^2 ≤ 3/n; and the transfer identity ⟨Z, d+Qd⟩ = √n⟨B(Z), (C+C^T)/2⟩ ≤ λ_max(B(Z)). Q is a self-adjoint orthogonal involution with ±1/n coefficients.
- **Lemma clip.** Checked every constant:
  - ramp: 8·10^6·2^{−40B} < 2^{−16B−1};
  - cell exponent: 10^{−6}·64^{l−1}/(64 L^2 η_0) with L^2 η_0 = 2^{2−12B};
  - support event E_l, checked against the global Lipschitz ramp, independently of earlier events;
  - McShane extension plus swap antisymmetrization, which is valid because E_{l−1} is swap-invariant;
  - Poincaré with gradients a.e. zero on zero sets;
  - net count (41en/m)^m and log(41e^2/2) ≤ 5.1;
  - level-set count (2en/k)^k with Lipschitz a√(2/k), giving exactly e^{−k};
  - f(m) ≤ 2.4√(ℓm) and ∫_0^{ℓ+2}(√u + .55)^2 du ≈ .613ℓ^2 ≤ .64ℓ^2 at ℓ ≥ 82;
  - √(4.9^2/82 + .64) = .966 < 1.045;
  - spectral sum 2.2·2^{1−6B}(17.07B + .43) < .001, thresholds .002.
  - Second case: only total support is needed at stage 1, and no stage-0 clip occurs.
- **Main score (flips.tex:201–211).**
  - Markov count: ≤ n·2^{−940A} ≤ βn lines.
  - Line variance: w_ℓ^2 e_ℓ < 2^{1−60A} and 4^j w_ℓ^2 2^{−100A(j+1)} q_ℓ^2 < 2^{2j+2−60A−100A(j+1)}, both ≤ 2^{−40B}.
  - Lip ≤ 2^{j+1+A(j+1)} ≤ 2^{2A(j+1)}.
  - Positive homogeneity plus subadditivity give < .004(1 + Σ2^{−j}) = .008.
- **Fallback (flips.tex:213–263).**
  - Variance of D_0 is exactly 1, and centred entries are ≤ 4.2 < 5.
  - By hand at v = 1, with h_{2m} = C(3m+1,m)/(m+1) and h_{2m+1} = C(3m+3,m+1)/(2m+3): constant of P = 1351/1351 = 1; positive singleton 0; negative singleton −1351/1351 = −1, from c_k^- = Σ_{u odd} h_u h_{k−1−u}, checked directly at k = 3; centred squared sum (7670978 − 1825201)/1825201 = 4327/1351.
  - Hence V = 649747/844375 = 92821/120625 exactly.
  - κ agrees with −8807798/23280625 given ⟨p̃,Rp̃⟩ = 578950/1825201.
  - (V−κ)^2/(−4κ) = .8706 < .8724 = .934^2.
  - Lemma cov: the three products are AB^TC/n programs in one input and its adjoint. Their formal means are V, V, κ (vac(ee^*) = ‖e‖^2, vac(ee) = ⟨e^*,e⟩), with an O(n^{−1/4}) op error and an O(n^{−1/2}) recentring.
  - Lemma fall: union-weight expansion; E TT^T ⪯ (V−κ)M + κM^2 with M = P_0 + P_2, because P − P^2 ⪰ 0; range T ⊂ range Π; block bound ‖T+T^T‖ ≤ ‖T‖ + 2‖ΠTΠ‖; total .9407 + .004 + .004 = .9487 < .955.
- **Margin.** S(C) = S(C̊) + 1 + S(EC − H). The bias costs ≤ √(3/n)·O(n^{1/4}), and Eℋ(−S(C)) ≤ −.037 + o(1). Lip(ℋ∘C) ≤ polylog/√n gives the .025 margin with superpolynomially small failure.
- **Implementation.**
  - Split law: E[V | u] = ρν'h/(1 + (1−ρ)ν'hu).
  - Estimator: E[Z_obs | T_1] = h + O(n^{−2}) for both u = ±h, checked by direct algebra.
  - Likelihood ratio: (1 + C/n^2)^{n^2} = O(1), uniformly in ν ≥ 1−2r_0.
  - Weights: the line loss is O_t(n^{−1/2})-Lipschitz. Fixed ramp slopes give |Ĉ − C|_max = O_t(n^{−1/8}·polylog) = o(1).
  - SDP lift: the Schur block gives ‖A‖_op ≤ √n; inner radius 1 (λ_min 𝒳(0) = 1); lift distance 2‖·‖_F; ⟨𝒳(C) − 𝒳(0), 𝒳(A)⟩ = 4⟨C,A⟩.
  - Rounding: .01‖H − Â‖_1 ≤ .0002.
  - Validation: signed means ≥ ρν/(1 + (1−ρ)ν) ≥ ρν/2; m ≥ n/3 from ‖d‖_F = 1/√m; Hoeffding gives exp(−mρ^2ν^2/8) ≤ exp(−nρ^2ν^2/24).
  - Bernstein error: 2n^3·√(1/(4N)) = n^{−47} at N = n^{100}.
  - Count conditioning: binomial mode mass ≥ 1/(n^2+1), against an O(n^{−6}) failure probability.

COVERAGE:
Audited in full: flips.tex (all of Part V), Theorem 2's statement against Part V, Part N §2 (typed extension) as Part V uses it, Part C §1 (subpower bounds, coloring, moment inequality) and §5 (composition statement).

Not covered:
- The internal tensor estimates of Part T (A/B comparisons, cuts, matched strings) and the multiplication proofs of Part C §§2–4. These were read as dependencies but not re-derived, so REVIEW.md priority 2 remains partly open for T and C internals.
- Part N §§3–4 (barrier, descent, nesting): treated as given, as is the Theorem mom / Prop. 1 proof.
- The four-pair 10% table (flips.tex:34–41). Its formulas were checked (the recursion equals Part R's h_k, l_i = m_{i+1} − m_i, the constrained-variance formula, E W^k, q = 956963099/1.5·10^9, v_0 < .567459), but not the numbers.
- The value ⟨p̃,Rp̃⟩ = 578950/1825201 (check.py). The fallback inequality has slack .8706 vs .8724, so it does depend on this exact value.
- de Klerk–Vallentin Theorem 7.1, which I did not open.

DEPENDENCIES:
- Theorem mom (Part S, incl. "every fixed absolute moment uniformly bounded" and the same-cell polynomial clause).
- Theorem joint and the Part C ideal multiplication rules plus §1 subpower bounds.
- Part N §2 typed extension.
- Theorem channels (no barrier for B(q) when q > q_B; m_ν ≤ m_{B(q)}).
- Part N §3 finite descent.
- Part L singular-moment description (support ⊂ [0, ‖A_x‖]).
- Part R (1) constrained projection and the cubic word expansion.
- check.py (⟨p̃,Rp̃⟩); descent.py (10% table only); dkv Theorem 7.1; blm (Gaussian concentration/Poincaré).

ERRATA (wording only; none changes a statement):
1. flips.tex:254: "taking $W=Z=-(\one-\Omega)\circ S(E)$". W is undefined; (transfer) uses X and Z. It should read "taking $X=Z=\dots$".
2. flips.tex:206: "by comparison to $\Omega$". The bound is w_ℓ^2 e_ℓ, from Var ≤ E|Y_0 − H|^2 on a line. Suggest "by comparison to $H$, since $\operatorname{Var}\le\E|Y_0-H|^2$".
3. Lemma clip (flips.tex:119–121): state that ‖V‖_F ≤ n2^{2B} holds surely, since it pays for the discarded events, and that "large n" is uniform over 100 ≤ B ≤ C_t(1+log log n). (maincost) sums J+1 applications with B up to A(J+1), so it needs that uniformity. The proof supplies it, because every quantity is a fixed power of log n.
4. Lemma lines proof (flips.tex:79): "dominate $A(j+1)$" should be "dominate $100A(j+1)+1001A$", the weight exponent plus the extracted factor. The argument is unchanged.
Optional: flips.tex:309 asserts O(n^{−6}) with no derivation. The binding term is the mesh coupling, O_t(n^{−80}); every other failure is superpolynomially small. One clause would make this explicit.

EXPOSURE:
- The general r_B result rests on the given q_B enclosure and Theorem channels, and on check.py's ⟨p̃,Rp̃⟩. The fallback margin .9487 vs .955 is tight to about 1e-3 in the .934 bound.
- The 10% short route also rests on the unverified descent.py table. Theorem 2 does not need it.
- The polynomial bit-time claim rests on dkv Theorem 7.1.
- Part T/C internals are trusted, not re-derived.

RESOURCES:
Read main.tex (Intro, Thms 1–2, Parts T, C, R, B §§1–4, L, N), squares.tex, flips.tex, REVIEW.md and STATUS.md. No Python, scripts or numerics run. All arithmetic was done by hand. One file written (this one).

| step | location | status | note |
|---|---|---|---|
| Max-norm subpower bound for raw intermediates | flips 8–10 | checked | uniform moments + union bound |
| Op-norm bound via trace = cell average, Markov with large l | flips 10–11 | checked | n·C_l·n^{−2lδ}; Y∘W is a same-cell polynomial in Theorem mom |
| Raw–ideal telescoping, n^{O(δ)} per step | flips 13 | checked | max norm for entry gates, op/√n for matrix gates; X/q exactly ideal |
| Ideal inputs satisfy subpower bounds | flips 13; Part C §1; N §2 | checked | coloring decoupling and moment inequality read; typed: bounded centred multipliers |
| UI: expected limits = formal; m = formal mean | flips 13 | checked | (avg f)^2 ≤ avg f^2; M_l^2 ≤ M_{2l} |
| Programs covered (single-input spectral, odd scalar in (R,X), Lemma cov products) | flips 13, 20, 237–242 | checked | all are polynomial programs of Theorem mom and one-input Part C rules |
| Fixed channel: q, second moment, posterior form, Lipschitz quantile | flips 16–17 | checked | atoms only at ±θ; density ≥ γ(1−θ)/(2θ) |
| Threshold path stays in the class; no barrier for ν when q > q_B | flips 19–20; N §§3–4 | checked | barrier nesting m_ν ≤ m_{B(q)}; N §§3–4 given |
| Rational coefficients and variances | flips 20 | checked | includes E[(R−1)R^a] = m_{a+1} − m_a |
| Cubic tail expansion and v_next ≤ 24v^2; (bias) | flips 22–31 | checked | Hermite expansion re-derived |
| Ten-percent four-pair table | flips 34–53 | not covered | formulas checked; numbers not (no computation) |
| (lip) Lipschitz/max bound 2^{A(j+1)} | flips 56–60 | checked | (t+j)(t+1) ≤ (t+1)^2(j+1) |
| Polylog truncation Y_J = Y_*; exponent recursion | flips 62 | checked | surrogate Lipschitz ≤ C_t K^{m(d−1)}; recursion dominates |
| Lemma lines: limits, summation, concentration | flips 64–80 | checked | uniform majorant C_{t,B}2^{−Bj}; erratum 4 |
| Lemma geom: ‖d‖_F ≤ √(3/n) and (transfer) | flips 98–113 | checked | all identities re-derived |
| Lemma clip, first assertion (scaled clipping) | flips 119–198 | checked | all constants recomputed; erratum 3 |
| Lemma clip, second assertion (after Q) | flips 121, 129, 137 | checked | total support suffices at stage 1 |
| Weights and line variance 2^{2j+2−60A−100A(j+1)} | flips 202–207 | checked | erratum 2 |
| (maincost) < .008 | flips 207–210 | checked | needs uniform-in-B "large n" (erratum 3) |
| Fallback D_0, projection, Hoeffding | flips 214 | checked | entries ≤ 4.2 |
| Lemma cov: P constant, singletons, squared sum, V | flips 228–235 | checked | by hand at v = 1 |
| Lemma cov: ⟨p̃,Rp̃⟩ = 578950/1825201 | flips 235 | not covered | κ consistent with it; script value |
| Lemma cov: promotion to operator estimates | flips 237–242 | checked | vac(ee^*), vac(ee) identifications |
| Lemma fall | flips 245–263 | checked | erratum 1; total .9487 |
| Margin and (gap) | flips 266–273 | checked | bias O(n^{−1/4}); concentration |
| Two splits; designated grid trial; likelihood ratio | flips 276–281 | checked | uniform in r ≤ r_0 and in H |
| Observable weights (Z_obs unbiased, concentration) | flips 283–289 | checked | conditional mean h + O(n^{−2}) verified for u = ±h |
| Optimization, SDP lift, uniqueness of maximizer | flips 291–300 | checked | (gap) makes H the unique maximizer; dkv Theorem 7.1 not opened |
| Rounding and validation | flips 302 | checked | m ≥ n/3; exp(−nρ^2ν^2/24) |
| Bit costs, enumeration, polynomial time | flips 304–307 | checked | Bernstein n^{−47}; designated trial ≤ n^{300} bits |
| Count conditioning; Theorem 2 assembly | flips 309; main 118–129 | checked | (n^2+1)·O(n^{−6}) → 0; both models, all r_0 < r_B, one algorithm |
| Part N typed extension as used | main 910–923 | checked | integrated δ_cd, retained finite expansion, typed automorphisms |
| Part T tensor estimates; Part C §§2–4 multiplication proofs | main 260–470 | not covered | dependency, not re-derived |
