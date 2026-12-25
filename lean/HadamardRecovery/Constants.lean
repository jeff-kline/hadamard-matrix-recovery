module

public import Mathlib

/-! Exact inequalities used in Part V, conditional on the stated covariance values. -/

@[expose] public section
namespace HadamardRecovery

theorem flip_enclosure :
    (1 - 2 * (14257 / 100000 : ℚ)) ^ 2 > 511 / 1000 ∧
    (1 - 2 * (14293 / 100000 : ℚ)) ^ 2 < 510 / 1000 := by
  norm_num

/-- Complete the square using the sign of the mixed covariance. -/
theorem fallback_quadratic (x : ℝ) :
    let V : ℝ := 92821 / 120625
    let κ : ℝ := -(8807798 / 23280625)
    (V - κ) * x + κ * x ^ 2 < (934 / 1000 : ℝ) ^ 2 := by
  dsimp only
  have h := sq_nonneg
    (2 * (-(8807798 / 23280625 : ℝ)) * x +
      (92821 / 120625 - (-(8807798 / 23280625 : ℝ))))
  ring_nf at h ⊢
  linarith

theorem margin_budget :
    (936 / 995 : ℚ) + 4 / 1000 + 4 / 1000 < 955 / 1000 ∧
    (25 / 1000 : ℚ) < 1 - 8 / 1000 - 955 / 1000 := by
  norm_num

end HadamardRecovery
end
