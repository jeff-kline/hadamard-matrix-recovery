module

public import Mathlib
public import HadamardRecovery.T6Defs
public import HadamardRecovery.T6Moments

/-! Frozen statements of Theorem 6 of Part S (`paper/squares.tex`, lines 6 to 13).
`theorem6` is proved in
`T6Assembly.lean` and the other two in `T6Moments.lean`.

Order of quantifiers: the law `ν`, the program and the constants `m` and `C` come before the
order `n`, the target `M` and the probability space, so `m` is "independent of order and
target" (line 7) and the bounds hold for every order and every target. The bounds are stated for
every `n`. That is formally stronger than for all large `n`, and equivalent here, because each
order has finitely many targets and the expectation depends only on `ν`, `n` and the target.
Each statement also asserts that its integrand is integrable, so Lean's convention that a
non-integrable function has integral zero plays no part. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

open MeasureTheory ProbabilityTheory

universe u

/-- Theorem 6, first sentence (`paper/squares.tex`, lines 7 to 11): "For any such output $Y$,
there is a scalar $m$ independent of order and target such that
$\norm{\E S(Y)-m\one}_F=O(n^{1/4})$, $\norm{\E S(Y)}_{\max}=O(1)$." The Frobenius bound is stated
in squared form, $\norm{\E S(Y)-m\one}_F^2 \le C\sqrt n$. -/
theorem theorem6 {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν] (hν : AllMoments ν)
    (Y : Prog d) :
    ∃ m C : ℝ, ∀ (n : ℕ) (M : SignHadamard n) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : CellModel ν n P),
      (∀ i j, Integrable (fun ω => gauge M (Y.eval M (X.W' ω)) i j) P) ∧
      (∀ i j, |∫ ω, gauge M (Y.eval M (X.W' ω)) i j ∂P| ≤ C) ∧
        ∑ i, ∑ j, ((∫ ω, gauge M (Y.eval M (X.W' ω)) i j ∂P) - m) ^ 2 ≤ C * Real.sqrt n := by
  exact theorem6_proof ν hν Y

/-- Theorem 6, second sentence (`paper/squares.tex`, line 12): "The same estimates hold for the
expectation of any fixed polynomial in the gauged entries of several outputs at the same cell,
relative to its own scalar." The outputs `Ys t` are evaluated on the same sample at the same cell
`(i, j)`, and the polynomial gets its own scalar `m`. -/
theorem theorem6_poly {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν]
    (hν : AllMoments ν) (k : ℕ) (Ys : Fin k → Prog d) (p : MvPolynomial (Fin k) ℝ) :
    ∃ m C : ℝ, ∀ (n : ℕ) (M : SignHadamard n) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : CellModel ν n P),
      (∀ i j, Integrable
          (fun ω => MvPolynomial.eval (fun t => gauge M ((Ys t).eval M (X.W' ω)) i j) p) P) ∧
      (∀ i j, |∫ ω, MvPolynomial.eval (fun t => gauge M ((Ys t).eval M (X.W' ω)) i j) p ∂P|
          ≤ C) ∧
        ∑ i, ∑ j, ((∫ ω, MvPolynomial.eval (fun t => gauge M ((Ys t).eval M (X.W' ω)) i j) p ∂P)
          - m) ^ 2 ≤ C * Real.sqrt n := by
  exact theorem6_poly_proof ν hν k Ys p

/-- Theorem 6, third sentence (`paper/squares.tex`, line 12): "In particular every fixed absolute
moment is uniformly bounded." For every real exponent `q ≥ 0`, the absolute moment of order `q`
of each gauged entry is finite (integrable) and bounded uniformly in the order, the target and
the cell. -/
theorem theorem6_absMoment {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν]
    (hν : AllMoments ν) (Y : Prog d) (q : ℝ) (hq : 0 ≤ q) :
    ∃ C : ℝ, ∀ (n : ℕ) (M : SignHadamard n) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : CellModel ν n P) (i j : Fin n),
      Integrable (fun ω => |gauge M (Y.eval M (X.W' ω)) i j| ^ q) P ∧
        (∫ ω, |gauge M (Y.eval M (X.W' ω)) i j| ^ q ∂P) ≤ C := by
  exact theorem6_absMoment_proof ν hν Y q hq

end
end HadamardRecovery
end
