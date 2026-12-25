module

public import Mathlib

/-! Squared norms avoid division by an order-dependent square root. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {ι : Type*} [Fintype ι]

def energy (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

/-- A flat transform of a probability vector has each coordinate at least -1/n. -/
theorem flat_lower (n : ℝ) (K : ι → ι → ℝ) (d : ι → ℝ)
    (prob : ∑ i, d i = 1) (nonneg : ∀ i, 0 ≤ d i)
    (flat : ∀ i j, -(1 / n) ≤ K i j) (i : ι) :
    -(1 / n) ≤ ∑ j, K i j * d j := by
  calc
    -(1 / n) = ∑ j, -(1 / n) * d j := by rw [← Finset.mul_sum, prob, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (flat i j) (nonneg j)

/-- Last algebraic step of the direction bound. Here q denotes Qd.
The two matrix identities needed from the geometry lemma are hypotheses. -/
theorem direction_energy (n : ℝ) (d q : ι → ℝ)
    (prob : ∑ i, d i = 1) (nonneg : ∀ i, 0 ≤ d i)
    (lower : ∀ i, -(1 / n) ≤ q i) (iso : energy q = energy d)
    (hsymm : energy (fun i => d i + q i) ≤ 4 / n) :
    energy d ≤ 3 / n := by
  have h : energy d + energy q - 2 / n ≤ energy (fun i => d i + q i) := by
    calc
      _ = ∑ i, (d i ^ 2 + q i ^ 2 - (2 / n) * d i) := by
        unfold energy
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, prob, mul_one]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        change d i ^ 2 + q i ^ 2 - (2 / n) * d i ≤ (d i + q i) ^ 2
        have ht := mul_le_mul_of_nonneg_left (lower i) (nonneg i)
        simp only [div_eq_mul_inv] at ht ⊢
        nlinarith
  simp only [div_eq_mul_inv] at h hsymm ⊢
  linarith

/-- A bound on the sum of squared biases controls all directions at once. -/
theorem bias_pairing (b d : ι → ℝ) (B n : ℝ)
    (hb : energy b ≤ B) (hd : energy d ≤ 3 / n) :
    (∑ i, b i * d i) ^ 2 ≤ B * (3 / n) := by
  have hn : 0 ≤ energy d := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ energy b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b d).trans
    (mul_le_mul hb hd hn (hp.trans hb))

end
end HadamardRecovery
end
