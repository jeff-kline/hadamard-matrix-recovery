module

public import Mathlib

/-! Finite deterministic steps from the objective margin in Part V. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Cells can be indexed by `Fin n × Fin n`. -/
def mass (H A : ι → ℝ) : ℝ := ∑ i, |H i - A i|

def score (C A : ι → ℝ) : ℝ := ∑ i, C i * A i

def roundSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- The sign gauge turns box-feasible displacements into nonnegative weights. -/
theorem gauge_eq_abs (h a : ℝ) (hs : h = 1 ∨ h = -1) (ha : |a| ≤ 1) :
    h * (h - a) = |h - a| := by
  obtain ⟨lo, hi⟩ := abs_le.mp ha
  rcases hs with rfl | rfl
  · rw [abs_of_nonneg (sub_nonneg.mpr hi), one_mul]
  · rw [abs_of_nonpos (sub_nonpos.mpr lo), neg_one_mul]

theorem round_eq_of_close (h a : ℝ) (hs : h = 1 ∨ h = -1) (hd : |h - a| < 1) :
    roundSign a = h := by
  obtain ⟨lo, hi⟩ := abs_lt.mp hd
  unfold roundSign
  rcases hs with rfl | rfl
  · simp [show (0 : ℝ) ≤ a by linarith]
  · simp [not_le.mpr (show a < 0 by linarith)]

/-- Discharge the last step for any feasible set. The margin and solver accuracy
are explicit hypotheses. There is no probabilistic hypothesis on the score here. -/
theorem recover_of_margin (K : Set (ι → ℝ)) (C H A : ι → ℝ)
    (hs : ∀ i, H i = 1 ∨ H i = -1) (hh : H ∈ K) (ha : A ∈ K)
    (gap : ∀ X ∈ K, mass H X / 100 ≤ score C H - score C X)
    (opt : ∀ X ∈ K, score C X - score C A ≤ 1 / 5000) :
    mass H A ≤ 1 / 50 ∧ (fun i => roundSign (A i)) = H := by
  have bound : mass H A ≤ 1 / 50 := by linarith [gap A ha, opt H hh]
  refine ⟨bound, ?_⟩
  funext i
  have hcell : |H i - A i| ≤ mass H A := by
    exact Finset.single_le_sum (f := fun j => |H j - A j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  exact round_eq_of_close _ _ (hs i) (by linarith)

/-- The margin degrades by at most the largest change in a score entry. -/
theorem score_stability (C D H A : ι → ℝ) (δ : ℝ)
    (hδ : ∀ i, |C i - D i| ≤ δ) :
    score C H - score C A - (score D H - score D A) ≤ δ * mass H A := by
  unfold score mass
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ = (C i - D i) * (H i - A i) := by ring
    _ ≤ |(C i - D i) * (H i - A i)| := le_abs_self _
    _ ≤ δ * |H i - A i| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hδ i) (abs_nonneg _)

end
end HadamardRecovery
end
