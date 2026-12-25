Verdict: EQUAL WITH NOTES

# R6 M0 statement-fidelity audit: Theorem 6 of Part S

Scope: `lean/HadamardRecovery/T6Defs.lean`, `T6Statements.lean` (with `T6Probes.lean` for item 8), branch `lean-t6` at a7a6187, against `paper/squares.tex` lines 1–15 and printed Theorem 6 (`pdftotext paper/main.pdf -`, lines 2657–2665 of the text dump: the number and wording match the source). Theory only; nothing was built or run.

CI: run 51735875946 has head SHA a7a61879bf36…, branch `lean-t6`, conclusion success. Log: "OK: no warnings other than sorry (8 sorry warnings)"; `theorem6`, `theorem6_poly`, `theorem6_absMoment` depend on `[propext, sorryAx, Classical.choice, Quot.sound]`; `probe_prop1_quotient` and `probe_cell_factor` depend on `[propext, Classical.choice, Quot.sound]` (no sorry); "axiom report lines: 93".

Method: I formed the view below from the paper and the Lean files first, then read route §4 (R6-theorem6-scope.md lines 179–197).

## Definition table

| Lean name | paper words (squares.tex:line) | verdict | note |
|---|---|---|---|
| `gauge` (Matrix.lean:16) | "Write $S(Y)=H\circ Y$" (4) | EQUAL | `M.H i j * f i j`. |
| `triple` (Matrix.lean:20) | "matrix products $AB^\top C/n$" (5) | EQUAL | `(∑ y, ∑ a, A x a * B y a * C y b) / n` = $(AB^\top C)_{xb}/n$. At n = 0 the index type is empty, so dividing by 0 does no harm. |
| `SignHadamard` (Squares.lean:14) | "real sign Hadamard $H$" (27); "target $H$ may vary with $n$" (4) | EQUAL | ±1 entries, row and column orthogonality. Non-empty at n = 1, 2 (`SignHadamard.one`, `signHadamardTwo`). |
| `Prog.input` / `eval` | "Consider arrays $H\circ W^{(a)}$" (5) | EQUAL | Evaluates to `M.H i j * W a i j`, the physical array, not W. |
| `Prog.one` | "Include the constant multiplier one" (5) | EQUAL | Evaluates to `M.H` = $H\circ\mathbf 1$. Its gauge is the all-ones matrix, which is what makes polynomials in gauged entries expressible (see `theorem6_poly`). |
| `Prog.smul`, `Prog.add` | "fixed linear combinations" (5) | EQUAL | Real coefficients. Allowed at every depth, including under products, so the class is not narrower. |
| `Prog.odd3` | "odd entrywise products" (5) | EQUAL | Ternary only. Nesting gives every odd length ≥ 3, and length 1 is the output itself. No binary or other even product can be formed: every output keeps a single factor of H (invariant: each constructor preserves "odd in H"), so wider-class falsity (S(H∘H) = H, at Frobenius distance ≍ n from every mJ) cannot occur. |
| `Prog.prod3` | "$AB^\top C/n$ … Longer alternating odd products … follow by composition" (5) | EQUAL | `prod3 (prod3 A B C) D E` = $AB^\top CD^\top E/n^2$. Free composition with `odd3` and linear combinations is the paper's "composition". |
| `Prog` (finite term) | "All coefficients and program sizes are fixed" (5) | EQUAL | Y is bound before `∃ m C`, so it is fixed independently of n. |
| `AllMoments` | "having fixed finite moments of every order" (5) | EQUAL | `Integrable (|w a|^k) ν` for every coordinate a and k : ℕ. By Hölder this is equivalent to every mixed monomial of one cell being integrable. "Fixed": ν is bound before n. |
| `CellModel.W`, `.meas` | "real cell vectors $(W^{(a)}_{ij})_a$" (5) | EQUAL | One `Fin d → ℝ` vector per cell `Fin n × Fin n`. |
| `CellModel.indep` | "independent" (5) | EQUAL | `iIndepFun W P` over cells of vector-valued maps: independent across cells, with dependence inside a cell allowed (route §4.1). |
| `CellModel.law` | "identically distributed" (5) | EQUAL | `P.map (W c) = ν` for every cell. Together with independence, the joint law is ⊗ν, so every expectation in the statements depends only on (ν, n, H), not on (Ω, P, X). |
| `CellModel.W'` | $W^{(a)}_{ij}(\omega)$ | EQUAL | `X.W (i, j) ω a`. Index order (a, i, j) matches `Prog.eval`. |
| `𝟙` in $m\mathbf 1$ | `\one` = `\mathbf 1`, "the all-ones matrix" (main.tex:28, 116) | EQUAL | Lean subtracts the same m in every cell. |

## Statement table

| Lean name | paper words (squares.tex:line) | verdict | note |
|---|---|---|---|
| `theorem6` | "For any such output $Y$, there is a scalar $m$ independent of order and target such that $\norm{\E S(Y)-m\one}_F=O(n^{1/4})$, $\norm{\E S(Y)}_{\max}=O(1)$" (7–11) | EQUAL | Order: ν, Y, then `∃ m C`, then `∀ n M Ω P X`. m does not depend on order, target or probability space, and C is uniform over n and over H. The squared form $\sum(\E-m)^2\le C\sqrt n$ is equivalent to $\norm{\cdot}_F\le\sqrt C\,n^{1/4}$. "For every n" is formally stronger than eventual O(·) but mathematically equivalent here: each n has finitely many H, the expectation depends only on (ν, n, H), and $\sqrt n\ge1$ for n ≥ 1, so the finitely many small n are absorbed into C. It also follows the paper's "H may vary with n", since the sup over H at each n is a max over a finite set. There is no Integrable conjunct, but the integrand is integrable under the hypotheses (item 3), so the Bochner integral is the true expectation and the statement is exactly as strong as the paper's. SHOULD FIX S1 makes this visible. |
| `theorem6_poly` | "The same estimates hold for the expectation of any fixed polynomial in the gauged entries of several outputs at the same cell, relative to its own scalar" (12) | EQUAL | `MvPolynomial (Fin k) ℝ` is evaluated at `gauge M ((Ys t).eval M (X.W' ω)) i j`: one X, one ω and one cell for all outputs. `∃ m C` comes after p, so each polynomial has its own scalar. Both estimates are present. It is true: each monomial in gauged entries is S of a program, because $S(A)\circ S(B)\circ S(C)=S(A\circ B\circ C)$, $S(A)\circ S(B)=S(H\circ A\circ B)$ and $1=S(H)$. So it reduces to `theorem6` and is no wider than the paper. Integrability: same as `theorem6` (S1). |
| `theorem6_absMoment` | "In particular every fixed absolute moment is uniformly bounded" (12); "Applying the same expansion to even powers bounds the absolute moments of all lower orders" (110) | EQUAL | Real q ≥ 0 via `Real.rpow`. That is formally wider than natural exponents, and still true by Lyapunov: $\E|Z|^q\le(\E Z^{2k})^{q/2k}$, with $Z^{2k}$ a polynomial covered by `theorem6_poly`. `Integrable` is in the conclusion. C comes after q and before `∀ n M Ω P X i j`, so it is uniform in cell, order and target. At q = 0, `|x|^0 = 1` (rpow), which is trivially fine. A gauged entry and a physical entry have the same absolute value, since $|H_{ij}|=1$. Absolute moments of a polynomial of several outputs are covered too, since such a polynomial is S of one program. |

## Item-by-item (task checks 1–8)

1. Definitions: all EQUAL (table above). The Lean class is exactly the paper's: not narrower, because smul/add are allowed under products and longer products come from nesting, and not wider, because no even product is possible.
2. Quantifiers: correct (see the `theorem6` row). "For every n" is formally stronger and mathematically equivalent.
3. Integrability: every output entry is a polynomial in finitely many coordinates $W^{(a)}_c$. Each coordinate is measurable and lies in $L^p$ for every p, by `AllMoments` and `law`. Products of finitely many such variables are integrable by generalized Hölder, which needs no independence. So the integrands of `theorem6` and `theorem6_poly` are integrable, the integral-zero convention never applies, and the statements are exactly as strong as the paper's. Adding `Integrable` costs little: the route must prove "all-$L^p$ closure under `Prog`" anyway for the `Integrable` conjunct of `theorem6_absMoment`. Recommended (S1).
4. `theorem6_poly`: one evaluation point, one shared X, the same (i, j), and its own m. All correct.
5. `theorem6_absMoment`: real exponent, integrability present, uniform over (i, j), n and H. Correct.
6. Vacuity and falsity: the hypotheses are satisfiable. Examples: ν = dirac 0, dirac 1, or the law of (O, O·ε) with O Bernoulli and ε a sign, which has bounded support and so all moments. A cell model exists: `Measure.pi` over `Fin n × Fin n` with coordinate maps, at u = 0. SignHadamard exists at n = 1, 2. None of the three statements is false as written. S(H∘H) is not expressible, because there is no binary product (the H-parity invariant). `odd3 one one one` = H, whose gauge is all-ones (m = 1, no error). Spot check: `prod3 X X X` with X = H∘W, W centred, unit variance, gives $\E S = \E[W^3]/n$ in every cell, which is bounded. I found no admitted program that the paper excludes.
7. `Ω : Type u` with `[MeasurableSpace Ω]` and `[IsProbabilityMeasure P]`: no undue restriction. The theorems are universe-polymorphic, so u = 0 contains the canonical product space, and other universes can use ULift. `[IsProbabilityMeasure ν]` is implied whenever a CellModel exists, so it is harmless.
8. Probes: `probe_cell_factor` takes an arbitrary `X : CellModel ν n P` and uses `X.indep.integral_fun_prod_comp`, `X.meas` and `X.law` (T6Probes.lean:41–45), with no sorry per CI. This shows the `indep` and `law` fields have the shape Mathlib's independence API needs, so the definitions are usable. It does not show non-vacuity, because it assumes X and constructs none. Non-vacuity holds mathematically (item 6) but is not certified in Lean (S2).

## Route §4 checklist

| # | route item | verdict | note |
|---|---|---|---|
| 1 | Independence across cells of vector maps | AGREE | `iIndepFun W P`, W indexed by `Fin n × Fin n`, valued in `Fin d → ℝ`. |
| 2 | Law fixed, before n; Ω inside ∀ n | AGREE | ν is a theorem argument, and Ω is under `∀ n`. |
| 3 | `∃ m C, ∀ n M …`; all-n is stronger and true | AGREE, with refinement | Formally stronger. Mathematically equivalent, because each n has finitely many H, the expectation depends only on (ν, n, H), and $\sqrt n\ge1$. |
| 4 | Target uniformity; physical inputs | AGREE | `∀ n (M : SignHadamard n)`. `input` evaluates to `M.H i j * W a i j`. ν is independent of M. |
| 5 | Output class (ternary odd3, triple/n, one, real coefficients, nesting, not narrower) | AGREE | All six sub-points hold. The S(H∘H) = H counterexample to a binary product is correct: $\norm{H-mJ}_F^2\ge n^2(1+m^2)-2|m|n^{3/2}$. |
| 6 | `AllMoments` literal reading | AGREE | The literal reading is used, so the equivalence does not need auditing. |
| 7 | Integral-zero convention; main statement safe "because its proof computes E exactly" | AGREE on the conclusion, DISAGREE on the reason | `theorem6`/`_poly` are safe because the integrand is integrable under the hypotheses (generalized Hölder), which is a property of the statement. How the proof computes E is not the reason. `absMoment` has `Integrable`, as the route requires. I recommend adding `Integrable` to the other two as well (S1), so that no reader has to make this argument. |
| 8 | Real q via rpow | AGREE | `(q : ℝ) (hq : 0 ≤ q)`, `|·| ^ q`. |
| 9 | Own ∃ m per polynomial; same X, same cell | AGREE | Holds. |
| 10 | Internal definitions (Option B only) | N/A | The statements mention only `Prog`, `Prog.eval`, `AllMoments`, `CellModel`, `W'`, `gauge`, `triple`, `SignHadamard` and Mathlib integrals, all audited above. The route's `evalW` etc. appear only in T6Route.lean. |
| 11 | Use existing `gauge` | AGREE | `gauge M (Y.eval M …)`. |

## MUST FIX

None.

## SHOULD FIX

**S1. Integrability conjuncts in `theorem6` and `theorem6_poly`** (strengthening, still true; changing a frozen statement needs owner approval). Replace the conclusion of `theorem6` (T6Statements.lean:30–31) with:

```lean
      (∀ i j, Integrable (fun ω => gauge M (Y.eval M (X.W' ω)) i j) P) ∧
      (∀ i j, |∫ ω, gauge M (Y.eval M (X.W' ω)) i j ∂P| ≤ C) ∧
        ∑ i, ∑ j, ((∫ ω, gauge M (Y.eval M (X.W' ω)) i j ∂P) - m) ^ 2 ≤ C * Real.sqrt n := by
```

and the conclusion of `theorem6_poly` (lines 42–45) with:

```lean
      (∀ i j, Integrable
          (fun ω => MvPolynomial.eval (fun t => gauge M ((Ys t).eval M (X.W' ω)) i j) p) P) ∧
      (∀ i j, |∫ ω, MvPolynomial.eval (fun t => gauge M ((Ys t).eval M (X.W' ω)) i j) p ∂P|
          ≤ C) ∧
        ∑ i, ∑ j, ((∫ ω, MvPolynomial.eval (fun t => gauge M ((Ys t).eval M (X.W' ω)) i j) p ∂P)
          - m) ^ 2 ≤ C * Real.sqrt n := by
```

Cost: small. The route needs the same "every `Prog.eval` entry is in all $L^p$" lemma for `theorem6_absMoment` anyway.

**S2. Non-vacuity probe for `CellModel`.** Add to T6Probes.lean, proved without sorry:

```lean
/-- Non-vacuity of the cell model: every probability law `ν` has a cell model of every order,
on the product space with the coordinate maps. -/
theorem probe_cellModel_nonempty {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν]
    (n : ℕ) : Nonempty (CellModel ν n (Measure.pi (fun _ : Fin n × Fin n => ν))) :=
  ⟨{ W := fun c ω => ω c
     meas := fun c => measurable_pi_apply c
     indep := sorry  -- independence of coordinates under `Measure.pi`
     law := sorry }⟩ -- `(Measure.pi _).map (eval c) = ν`
```

The two `sorry`s mark proof obligations to discharge before merging. I have not checked the Mathlib lemma names that discharge them: look near `iIndepFun` for product measures and `measurePreserving_eval`. The probe has no bearing on the frozen statements' meaning. It certifies in Lean that the hypotheses can be met.

**S3 (docstring).** T6Statements.lean:11–12, "which is stronger than for all large `n`": add "formally; here it is equivalent, because each order has finitely many targets and the expectation depends only on ν, n and H." Optional.

## Note on this copy

This is the report as written on 25 December 2026 for commit a7a6187 on the branch `lean-t6`. "Route §4" and "R6-theorem6-scope.md" refer to the private working note that planned the formalization. After the report:

- S1 and S3 were adopted word for word in commit e09d2ac: `theorem6` and `theorem6_poly` assert that their integrands are integrable, and the docstring explains why stating the bounds for every order is equivalent here;
- S2 was added as `probe_cellModel_nonempty` in `T6Probes.lean` and proved without `sorry`.

The statements and the definitions in `T6Defs.lean` are unchanged since e09d2ac. All three theorems were proved on `lean-t6` and checked in CI run 51743360028 on commit d163654, with no `sorry` and only the standard axioms.
