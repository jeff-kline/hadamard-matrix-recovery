# Proof audit: analytic steps behind p_* ≤ 0.42499 and q_B ≤ 0.511

STAGE: PROOF-AUDIT
VERDICT: VERIFIED (for the six listed steps and the certificate interface, within the scope below; minor wording errata only)

CLAIM:
The analytic steps that the verification scripts bracket.py, tailcheck.py and channels.py rely on hold. These are the moment recurrence and the two-band density, e(v) = (1/π)∫H_v dt, the scalar limit M(a), polynomial density, monotonicity of the transfers, the soundness of the quadrature enclosures, the compact-interval selection, the small-variance cubic, the sup–inf characterization of p_*, the flip kernel K_q and the channel comparison. Together with the finite checks they give 0.42480 ≤ p_* ≤ 0.42499 and 0.510 ≤ q_B ≤ 0.511 in the formal model of Parts B, F and N. The scripts check the inequalities the argument needs, with the correct rounding directions.

EVIDENCE: (line numbers refer to paper/main.tex in the `_release` checkout)

Step 1 (moments, contour, e(v)):
- Recurrence (515–518). x acts as 1 + √v L_c, where L_c prepends c and removes a leading c* with weight ⟨c,c⟩ = 1, and L_c* = L_{c*}. Pairings are noncrossing between slots of opposite parity, each with weight v. The leftmost slot is either the identity (giving h_{k−1}) or paired across an even interior u and an exterior k−2−u, both returning to vacuum. This gives h_k = h_{k−1} + v Σ_{u even} h_u h_{k−2−u}. Gram entries: ⟨z_i,z_j⟩ = vacuum coefficient of a length-2(i+j+1) alternating product, and ⟨1,z_i⟩ = h_{2i+1}. Checked.
- Generating functions (659–661, 702–704). I re-derived zg = 1 + b + v g² and zb = g + v g b coefficient by coefficient. Then w = z − vg gives b = g/w, g = w/(w²−1), b = 1/(w²−1) and z = w + vw/(w²−1). Checked.
- Contour (663–667, 719–724). The integrand z(w)^j g(w) z'(w) is rational with poles only at ±1, so no branch choice arises and the residue theorem applies to any cycle with winding number 1 about ±1. On the arcs w = ±½√(u(u−v)) + (i/2)√((u_+−u)(u−u_−)) I verified |w|² = u − 1 (using u_+u_− = 4) and |w²−1|² = vu. The latter is exactly the condition Im z = 0, since Im z = Im w·[1 − v(|w|²+1)/|w²−1|²]. I also verified Re z = 2a(u−1)/u = ±t(u), −Im g = Im w/v ≥ 0 and Im b/Im g = 2a/u = ±√(1−v/u). Since u_0 ≥ 1 always (u_− ≥ 1 ⟺ v ≤ 1), t is increasing on [u_0,u_+]. The loop geometry holds as stated: the inner real crossing is √(u_−−1) < 1 for v < 1, the outer is √(u_+−1) > 1, and the loop is simple because |Re w| is monotone. Subtracting the conjugate arcs gives the density Im w/(πv) in t, and λ is the odd moment weight.
- Limit formula. ∫(1−λ²)dμ = 2∫(v/u)(uH_v/(2πv))dt = (1/π)∫H_v dt. This is (1) of Part F. The equality e = inf_d e_d needs λ in the L²(μ) closure of odd polynomials; this follows from Weierstrass on the compact support with an odd continuous extension across any gap, then symmetrization. At v = 1 I recomputed the substitution x = √((3−u)/(1+u)) in full: the integrand is (1/4)(3−x²)(9+x²)x²/(1+x²)², which matches the bracket at 676, and the integral gives 5/3 − 9√3/(4π). Checked.

Step 2 (M(a), density):
- For odd f, E(1 − f(1+√sG))² equals the risk of estimating a uniform sign B from B + √sG. The Bayes risk is E[1 − tanh²] = e^{−a/2}E sech(√a G) = (2) at 728, with a = 1/s. Polynomial density in L² of the symmetric two-Gaussian mixture: for f ⊥ polynomials, ∫e^{zy} f dρ is entire (Cauchy–Schwarz and exponential moments), and all its derivatives vanish at 0. So the measure f·ρ is zero (Fourier uniqueness). The odd projection is orthogonal for a symmetric ρ. M decreases in a termwise for x ≥ 0. Checked.

Step 3 (monotonicity, rounding up):
- Scalar map (620). The step "hence to both" is valid. W depends on (G_1, G_2) only through R_2 (and on the independent mask), and E[G_i | R_2] ∝ R_2 − 1, so E[W G_1] = E[W G_2] = 0. Averaging over G_2 preserves oddness (G_2 is symmetric), degree, mean and the zero G_1 coefficient, and does not increase norm. Checked.
- Matrix map (622). Each c_2 occurrence pairs with an opposite one. A c_2 letter shields the word below it, so an interval is fully contracted, acts as a scalar on any word, and has even length. Deleting even blocks from an alternating word preserves alternation, odd length and the initial orientation. The c_1 one-letter coefficient is proportional to the c coefficient, which is 0. The projection keeps the vacuum. So s_d(v_1) ≤ s_d(v_2). Checked.
- Limit identity (732–737). inf_d w_k(s_d(v)) = w_k(s(v)) by monotonicity and continuity for s > 0. inf_k is the M_k ↓ M limit, and the bracket stays positive because w_k ≤ v_0. So W_p(v) = Φ(s(v)) with Φ nondecreasing, and s(v) is nondecreasing. The upper test is sound: use e_hi → a_lo ≤ a, then Φ(1/a_lo) ≥ Φ(s(v)), and an upper bound on M with a positive denominator. The paper rightly avoids termwise monotonicity in a. The barrier induction (749) needs only W_p nondecreasing and V_0 ≥ v_0. The tail is sound: from 1/4, W_p(V) ≤ w_1(s_3(V)), computed exactly, and the cubic tail gives W_p(v) ≤ 100v² < v for v ≤ 10⁻³.
- Lower test (744). A barrier needs (1−p)M_k(s_d(v)) ≥ e_d(v). The paper does not compare against e_d ≥ e. It obtains the barrier through w_k(s_d) ≥ w_k(s(v)) and the equivalence Φ(s(v)) > v ⟺ (1−p)M(a) > e(v), using M_k ≥ M and a ≤ a_hi from the lower e endpoint. This direction is correct. A barrier gives inf_{d,k}[1 − e_d/M_k(s_d)] ≥ p, hence p_* ≥ 0.42480.

Step 4 (quadrature lemmas, 757–761):
- On the support, H_v² = (4+v)/u − 4/u² − 1, which is a concave quadratic in 1/u with its peak at u = 8/(4+v). So H_v is unimodal (also after extension by zero), the minimum on any cell is at an endpoint, and the maximum is at an endpoint unless the cell contains the peak. H_v ≤ 1 ⟺ (4+v)u − 4 ≤ 2u². This follows from 4(u−1) ≤ u² **together with vu ≤ u²**, i.e. u ≥ v, which holds on the range (low ≥ v). Equivalently, H = 2 Im w/u ≤ 2√(u−1)/u ≤ 1, using |w|² = u − 1, which is valid only for u ≥ v. This is an erratum, not a gap. For v near 2 and u < v the bound fails, because max H² = (v² + 8v)/16 > 1 once v > 1.657, but such u are never integrated.
- t increasing: both factors of (u−1)√(1−v/u) are nonnegative and nondecreasing for u ≥ max(1,v). For v < 1, u_− − 1 = 2(1−v)/(2+v+√(v²+8v)) ≥ (1−v)/3 ≥ 3.3·10⁻⁷ on the 10⁻⁶ grid, so the floored lower endpoint is ≥ 1. At v = 1 the code gives low = D exactly. Since floor(√floor X) = floor(√X), each floor is accurate to 1/D. The true Δt lies in (Δt_floor − 1, Δt_floor + 1)/D and is ≥ 0, so Σ lo·max(0,Δt_floor−1) ≤ ∫ ≤ Σ top·(Δt_floor+1). The π and √(2/π) bounds are correct.
- Derivatives. With T = tanh and S = sech: S' = −ST, S'' = S(2T²−1), S''' = ST(5−6T²) and S'''' = S(24T⁴−28T²+5). The bounds 1, 1, 1, 11, 57 are the triangle-inequality bounds on these polynomials, so they are valid (the true suprema are ≤ 1/2, 1, 5, 5). |d^j e^{−x²/2}| ≤ E|G|^j ≤ 3 for j ≤ 4. With √a ≤ 3 the product rule gives 3 + 36 + 162 + 3564 + 13851 = 17616 ≤ 20000. The composite Simpson error is (b−a)h⁴ max|f⁽⁴⁾|/180 = 9t⁴·20000/180. The tail bound is e^{−81/2}/9 ≈ 2.9·10⁻¹⁹. The decay helper is a sound outward Taylor enclosure (for x ≤ 4 the tail is at most term 60). Checked.

Step 5:
- Compact selection (631). Each U_{d,k} = {v : w_k(s_d(v)) < v} is open, because e_d and w_k are continuous for v > 0 and e_d < v/(1+v) (the cubic). A finite subcover of [tol, v_0] gives a uniform decrease, and iterates stay ≤ v_0. Checked.
- Cubic (552). I re-expanded xx*x·1. y = (2+2v)x − xx*x has vacuum coefficient 1, zero coefficient on c, and residual −√v c* − v(c*c + cc + cc*) − v^{3/2}cc*c, of squared norm v + 3v² + v³ ≤ 2v. For the scalar step, (3R−R³)/2 = 1 − (3ε²+ε³)/2, with error (27s² + 15s³)/4. Formula (2) then gives w ≤ s²/0.1459 ≤ 27.5v² ≤ 100v². Checked.
- Sup–inf (594–643). The reciprocal equivalence w_k < v ⟺ p > 1 − e_d/M_k holds, and identity (1) of Part R is verified algebraically. The span induction is sound. The minimum-variance element has orthogonal residual directions (first-order condition). The outermost-pair projection handles several noise letters. Gaussian A coordinates make R' Gaussian, and averaging preserves the zero linear coefficient. In the centered case Cauchy gives ≥ v_0. The final bound (2) is the standard minimum. Attainment (751) holds: an infimum of continuous functions is upper semicontinuous, the value is ≤ 0 for v ≤ 10⁻³ and ≤ 1/(1+v) for v ≥ 2. Checked.

Step 6 (flips):
- (2) at 963: I recomputed P(u | T, λ) = (1+uλT)/2, the posterior mean (T+uλ)/(1+uλT), and the averaged variance (1−T²)(1−λ²)/(1−T²λ²). This is concave in λ²: the second derivative in x is −2c(1−c)/(1−cx)³. The chord gives the erasure case (an equality there) and Jensen gives the BSC case.
- K_q: averaging (2) at λ² = q over the mixture φ e^{−a/2}cosh gives e^{−a/2}E K_q(√aG). I verified the identities (1−q)S/(1−qT²) = (1−q)cosh y/((1−q)cosh²y + q) = (√(1−q)/2)(S(y+h) + S(y−h)) and the z = e^{−y} rational form. Derivatives of K_q are bounded by √(1−q)·(the sech bounds), and K_q ≤ S ≤ 1, so the Simpson and tail bounds carry over. The numerator and denominator increase in z. Checked.
- The comparison and the barrier test at 970–974 (barrier ⟺ m_ν(s(v)) ≥ e(v)) mirror Part F. The lower test at q = 0.510 uses m_ν nondecreasing in s (a degraded channel). The tail ignoring Z is valid because the odd polynomials in R form a subclass, and w is increasing in the residual. Flip recovery (flips.tex:17–20) needs q > q_B for a mixed channel ν. It uses D_ν ≤ D_{B(q)} = 0, and m_B decreasing in q makes the case q ≥ 0.511 barrier-free. Checked.

Certificate interface (read only, nothing run):
- bracket.py:70–76, lower test. a = 1/l − 1 − 1/v uses the lower e endpoint, unrounded. scalar(a)[0] is a lower bound on M, and the script asserts (1 − 0.4248)m > h. This matches 744.
- bracket.py:77–97, descent. V_0 = ceil(Q(1−p)/p). For each step it uses h = upper e, a = 1/h − 1 − 1/v, the upper M bound scalar(a)[1], and checks rho > 0, W = ceil(Q/rho) and W + 50 < V. It stops at V ≤ 250000. This matches 745 and 749.
- tailcheck.py runs from 1/4 with d = 3, k = 1 at p = 42499/100000. Each step computes exact rationals and asserts w ≤ ceil < v. certify.spectral and certify.scalar build the correct Grams: moments[i+j] over the odd indices plus 0 gives h_even, h_odd and h_0 = 1. The scalar recurrence m_k = m_{k−1} + (k−1)s m_{k−2} holds (Stein). The script checks t < 1 ⟺ e < v/(1+v) and e < s/(1+s). This matches 746.
- channels.py. The barrier test at 0.51 and 27/40 uses the lower e endpoint and a lower m bound, asserting m > high. The descent at 0.511 has no (1−p) factor, which is correct because m_ν already includes the channel. The tail uses scalar(spectral(v,3),3,0), i.e. observed fraction 0. The rounding directions in binary_mmse are opposite-endpoint, as the monotonicity requires. This matches 1003–1007.
- orth: the integration range lies in [u_0, u_+] (H is extended by zero, and low = v exactly for v > 1). The crit test detects the peak cell exactly. Each floored H satisfies h ≤ H·D < h + 1. Matches 757.
- Minor interface notes, not defects:
  - bracket.py does not assert low ≥ D; F.recheck.py does. The analytic bound in Step 4 covers the grid.
  - bracket.py does not assert the final (480, 201570), but check.sh's cmp against bracket.log enforces it.
  - check.sh asserts __debug__ globally.

COVERAGE (per-step table):

| Step | Lines | Status | Note |
|---|---|---|---|
| 1a Moment recurrence, Gram, independence | 512–518 | checked | Prepend/remove adjointness and noncrossing pair decomposition re-derived |
| 1b Generating functions, w-parametrization | 655–662, 701–705 | checked | Coefficient-level derivation |
| 1c Contour deformation, band density | 663–668, 719–724 | checked | Rational integrand (no branches); \|w\|², \|w²−1\|², Re z, Im g, λ all verified; loop topology for v<1, =1, >1 |
| 1d e = inf_d e_d, formula (1), (3) of Part B | 669–679, 716, 724 | checked | Weierstrass plus odd extension; v=1 integral recomputed in full |
| 2 M(a) and L² density | 681–685, 726–730 | checked | Bayes identity; Laplace/Fourier uniqueness argument correct |
| 3a Scalar monotonicity | 620 | checked | "hence to both" correct but terse (see ERRATA) |
| 3b Matrix monotonicity | 622 | checked | Shielding: c_2 letters shield the words below them; alternation/parity preserved |
| 3c W_p identity and upward rounding | 732–737, 744–749 | checked | Lower test proved via monotone w_k, not e_d ≥ e |
| 4a H_v ≤ 1, unimodality, t increasing | 757 | checked | H_v ≤ 1 needs u ≥ v (ERRATA) |
| 4b Stieltjes sum soundness, π bounds | 757 | checked | ±1/D increments; floor√floor |
| 4c Sech/Gaussian derivative bounds, Simpson, tail | 759 | checked | 17616 ≤ 20000; the bounds 11, 57 are loose but valid |
| 4d Exp enclosures and monotone integrand | 761 | checked | Taylor tail ≤ term 60 for x ≤ 4 |
| 5a Compact selection | 631, 765 | checked | |
| 5b Small-variance cubic (matrix + scalar) | 548–552 | checked | Re-expanded; w ≤ 27.5v² |
| 5c Sup–inf characterization and span induction | 594–643, 751 | checked | Formal model only |
| 6a K_q identities and rational form | 981–991 | checked | |
| 6b (2) of N, concavity, comparison, barrier criterion | 959–975 | checked | |
| 6c Threshold structure (initial interval, closedness) | 976 | checked (light) | Argument sketched; closedness of finite inequalities accepted |
| 6d Lower bound/descent/tail for q_B | 1003–1007 | checked | |
| Interface bracket.py / tailcheck.py / channels.py / certify.py | — | checked (read only) | Directions match; not executed |
| Part C formal↔physical correspondence, Part N typed extension (912–923), sign-loss claims, Gaussian channel, Part D | — | not covered | Outside the assigned steps |

DEPENDENCIES:
- Part C and Part T: these supply the correspondence between physical programs and the formal word/Hermite model, including the claim at 604 that the labels agree and the claim at 606 that every gate expands on ideal inputs. Everything audited here is a statement about the formal model and rests on these parts. They were not audited.
- Part N typed extension (912–923), for nonbinary reports. Not audited.
- Correct execution of the scripts. Per the laptop policy, only their logic was audited. The logs were read (bracket.log ends "PASS 480 201570", channels.log ends "PASS 311 205890" and "Tail PASS 1/1000000"), but nothing was run.

ERRATA (wording only; none changes a result):
1. main.tex:757. "H_v ≤ 1 since 4(u−1) ≤ u²" omits that vu ≤ u² (u ≥ v) is also needed. Suggested fix: "since 4(u−1) ≤ u² and v ≤ u on the range". Without u ≥ v the bound is false for v > 4√2 − 4 ≈ 1.657.
2. main.tex:620. "and hence to both" should say why: the vector depends on (G_1, G_2) only through R_2 (and the independent mask), and E[G_i | R_2] is proportional to R_2 − 1.
3. main.tex:759. Optionally record the explicit forms S''' = ST(5−6T²) and S'''' = S(24T⁴−28T²+5), so that the bounds 11 and 57 are visibly triangle-inequality bounds.
4. main.tex:665 vs 720. Part B's variable u (on [0,3]) is Part F's u − 1 at v = 1. A one-clause remark would prevent confusion between the two parametrizations.

EXPOSURE:
- Residual risk in the headline numbers now lies outside these steps. It sits in the formal↔physical correspondence (Part C/T, not audited here) and in faithful execution of the integer code (not run). The analytic interface between the integrals and the finite checks shows no unsupported inference.
- Margins are thin by design. The lower test at p = 0.42480 clears its target by about 1.3·10⁻⁵ against a Simpson error of about 3.7·10⁻⁷, and the descent steps near v ≈ 0.84 are 5·10⁻⁵ to 4·10⁻⁴. Soundness depends on the enclosure directions, all of which I confirmed, not on the size of the margins.

RESOURCES: Theory-only reading of main.tex 440–780 and 860–1019, flips.tex 1–40, verification/bracket.py, channels.py, tailcheck.py, certify.py, check.sh, the head of F.recheck.py, the tails of the logs and the scope note. No Python, numerics or scripts were run. No subagents were used.
