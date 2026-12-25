module

public import Mathlib
public import HadamardRecovery.T6Assembly
public import HadamardRecovery.T6Gauge

/-! Route steps S10 and S11 of Theorem 6: several outputs at one cell, through the even product
rule, and absolute moments, through even powers (`paper/squares.tex`, lines 12, 15 and 110). -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

open MeasureTheory ProbabilityTheory

universe u

/-- A fixed polynomial in the gauged entries of several outputs is the gauged entry of one output:
constants are multiples of $S(H)=J$ and products are $S(H\circ Y_1\circ Y_2)$. -/
lemma exists_prog_of_poly {d k : ℕ} (Ys : Fin k → Prog d) (p : MvPolynomial (Fin k) ℝ) :
    ∃ Y : Prog d, ∀ (n : ℕ) (M : SignHadamard n) (W : Fin d → Fin n → Fin n → ℝ) (i j : Fin n),
      gauge M (Y.eval M W) i j
        = MvPolynomial.eval (fun t => gauge M ((Ys t).eval M W) i j) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨.smul a .one, fun n M W i j => ?_⟩
    rw [MvPolynomial.eval_C]
    change M.H i j * (a * M.H i j) = a
    rw [mul_left_comm, H_mul_self, mul_one]
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    refine ⟨.add P Q, fun n M W i j => ?_⟩
    rw [map_add, ← hP, ← hQ]
    change M.H i j * (P.eval M W i j + Q.eval M W i j)
      = M.H i j * P.eval M W i j + M.H i j * Q.eval M W i j
    ring
  | mul_X p t hp =>
    obtain ⟨P, hP⟩ := hp
    refine ⟨.odd3 .one P (Ys t), fun n M W i j => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, ← hP, gauge_even]
    rfl

/-- Theorem 6, second sentence: the proof of the frozen statement `theorem6_poly`. -/
lemma theorem6_poly_proof {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν]
    (hν : AllMoments ν) (k : ℕ) (Ys : Fin k → Prog d) (p : MvPolynomial (Fin k) ℝ) :
    ∃ m C : ℝ, ∀ (n : ℕ) (M : SignHadamard n) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : CellModel ν n P),
      (∀ i j, Integrable
          (fun ω => MvPolynomial.eval (fun t => gauge M ((Ys t).eval M (X.W' ω)) i j) p) P) ∧
      (∀ i j, |∫ ω, MvPolynomial.eval (fun t => gauge M ((Ys t).eval M (X.W' ω)) i j) p ∂P|
          ≤ C) ∧
        ∑ i, ∑ j, ((∫ ω, MvPolynomial.eval (fun t => gauge M ((Ys t).eval M (X.W' ω)) i j) p ∂P)
          - m) ^ 2 ≤ C * Real.sqrt n := by
  obtain ⟨Y, hY⟩ := exists_prog_of_poly Ys p
  obtain ⟨m, C, h⟩ := theorem6_proof ν hν Y
  refine ⟨m, C, fun n M Ω _ P _ X => ?_⟩
  simp only [← hY]
  exact h n M Ω P X

/-- An absolute power is at most one plus a larger even power. -/
lemma abs_rpow_le_one_add_pow (x q : ℝ) (N : ℕ) (hq : 0 ≤ q) (hN : q ≤ (2 * N : ℕ)) :
    |x| ^ q ≤ 1 + x ^ (2 * N) := by
  have h0 : 0 ≤ x ^ (2 * N) := (even_two_mul N).pow_nonneg x
  rcases le_total |x| 1 with h | h
  · have := Real.rpow_le_one (abs_nonneg x) h hq
    linarith
  · have h1 := Real.rpow_le_rpow_of_exponent_le h hN
    rw [Real.rpow_natCast, (even_two_mul N).pow_abs] at h1
    linarith

/-- Theorem 6, third sentence: the proof of the frozen statement `theorem6_absMoment`. -/
lemma theorem6_absMoment_proof {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν]
    (hν : AllMoments ν) (Y : Prog d) (q : ℝ) (hq : 0 ≤ q) :
    ∃ C : ℝ, ∀ (n : ℕ) (M : SignHadamard n) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : CellModel ν n P) (i j : Fin n),
      Integrable (fun ω => |gauge M (Y.eval M (X.W' ω)) i j| ^ q) P ∧
        (∫ ω, |gauge M (Y.eval M (X.W' ω)) i j| ^ q ∂P) ≤ C := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, q ≤ (2 * N : ℕ) := by
    refine ⟨⌈q⌉₊, (Nat.le_ceil q).trans ?_⟩
    exact_mod_cast Nat.le_mul_of_pos_left _ two_pos
  obtain ⟨_, C, h⟩ := theorem6_poly_proof ν hν 1 (fun _ => Y) (MvPolynomial.X 0 ^ (2 * N))
  refine ⟨1 + C, fun n M Ω _ P _ X i j => ?_⟩
  obtain ⟨hint, hbound, _⟩ := h n M Ω P X
  have hi := hint i j
  have hb := hbound i j
  simp only [map_pow, MvPolynomial.eval_X] at hi hb
  have hsum : Integrable (fun ω => 1 + gauge M (Y.eval M (X.W' ω)) i j ^ (2 * N)) P :=
    (integrable_const 1).add hi
  have hcont : Continuous fun x : ℝ => |x| ^ q := continuous_abs.rpow_const fun _ => Or.inr hq
  have hg : AEStronglyMeasurable (fun ω => gauge M (Y.eval M (X.W' ω)) i j) P := by
    obtain ⟨_, _, h1⟩ := theorem6_proof ν hν Y
    exact ((h1 n M Ω P X).1 i j).aestronglyMeasurable
  have hq' : Integrable (fun ω => |gauge M (Y.eval M (X.W' ω)) i j| ^ q) P := by
    refine hsum.mono' (hcont.comp_aestronglyMeasurable hg) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact abs_rpow_le_one_add_pow _ q N hq hN
  refine ⟨hq', ?_⟩
  refine (integral_mono hq' hsum fun ω => abs_rpow_le_one_add_pow _ q N hq hN).trans ?_
  rw [integral_add (integrable_const 1) hi, integral_const, probReal_univ, one_smul]
  have := (le_abs_self _).trans hb
  linarith

end
end HadamardRecovery
end
