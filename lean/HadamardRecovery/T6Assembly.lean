module

public import Mathlib
public import HadamardRecovery.Matrix
public import HadamardRecovery.Prop1G
public import HadamardRecovery.T6Bridge
public import HadamardRecovery.T6Expand
public import HadamardRecovery.T6Quotient
public import HadamardRecovery.Uniform

/-! Route steps S8 and S9 of Theorem 6 (`paper/squares.tex`, line 110): "sum the finitely many
diagrams with their cumulant coefficients. Their weighted constants give $m$, and the triangle
inequality gives the Frobenius bound." -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

open MeasureTheory ProbabilityTheory

universe u

/-- The diagram sum with a function of the kernel of the leaf cells inserted is the weighted sum
of the restricted sums. -/
lemma sum_restricted {d n : ℕ} {ρ κ ι L : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
    (D : LDiagram d ρ κ ι L) (m w : (L → L → Bool) → ℝ)
    (hw : ∀ τ : L → L → Bool,
      m τ = ∑ π : L → L → Bool, if (∀ l l', π l l' = true → τ l l' = true) then w π else 0)
    (M : SignHadamard n) (i j : Fin n) :
    (∑ σ : ρ → Fin n, ∑ τ : κ → Fin n,
        if σ D.pr = i ∧ τ D.pc = j then
          (∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s))) *
            m (cellKer fun l => (σ (D.lr l), τ (D.lc l))) else 0)
        / (n : ℝ) ^ Fintype.card ι
      = ∑ π, w π * D.restrictedSum π M i j := by
  unfold LDiagram.restrictedSum
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  congr 1
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : σ D.pr = i ∧ τ D.pc = j
  · rw [ite_eq_left h, hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hπ : ∀ l l', π l l' = true →
        cellKer (fun l₀ => (σ (D.lr l₀), τ (D.lc l₀))) l l' = true
    · rw [ite_eq_left ⟨h.1, h.2, hπ⟩, ite_eq_left hπ, mul_comm]
    · rw [ite_eq_right fun k => hπ k.2.2, ite_eq_right hπ, mul_zero, mul_zero]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [ite_eq_right fun k => h ⟨k.1, k.2.1⟩, mul_zero]

/-- A fixed linear combination of bounded functions, each close to a constant in the squared
Frobenius sense, is bounded and close to a constant. -/
lemma combine_bounds {K : Type*} [Fintype K] (β a C : K → ℝ) :
    ∃ m B : ℝ, ∀ (n : ℕ) (f : K → Fin n → Fin n → ℝ), (∀ k i j, |f k i j| ≤ 1) →
      (∀ k, ∑ i, ∑ j, (f k i j - a k) ^ 2 ≤ C k * Real.sqrt n) →
      (∀ i j, |∑ k, β k * f k i j| ≤ B) ∧
        ∑ i, ∑ j, ((∑ k, β k * f k i j) - m) ^ 2 ≤ B * Real.sqrt n := by
  let N : ℝ := Fintype.card K
  refine ⟨∑ k, β k * a k, max (∑ k, |β k|) (N * ∑ k, β k ^ 2 * C k), fun n f h1 h2 => ?_⟩
  constructor
  · intro i j
    refine le_trans ?_ (le_max_left _ _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h1 k i j)
  · let e := Fintype.equivFin K
    let X : Fin (Fintype.card K) → Fin n → Fin n → ℝ :=
      fun t i j => β (e.symm t) * (f (e.symm t) i j - a (e.symm t))
    have hX : (fun i j => ∑ t, X t i j)
        = fun i j => (∑ k, β k * f k i j) - ∑ k, β k * a k := by
      funext i j
      rw [← Finset.sum_sub_distrib]
      refine (Equiv.sum_comp e.symm fun k => β k * (f k i j - a k)).trans ?_
      exact Finset.sum_congr rfl fun k _ => mul_sub _ _ _
    have hf : ∀ t, frob2 (X t) ≤ β (e.symm t) ^ 2 * C (e.symm t) * Real.sqrt n := by
      intro t
      have h : frob2 (X t)
          = β (e.symm t) ^ 2 * ∑ i, ∑ j, (f (e.symm t) i j - a (e.symm t)) ^ 2 := by
        simp only [frob2, X, mul_pow, ← Finset.mul_sum]
      rw [h, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h2 _) (sq_nonneg _)
    have h := frob2_sum_le X
    rw [hX] at h
    change frob2 (fun i j => (∑ k, β k * f k i j) - ∑ k, β k * a k) ≤ _
    refine h.trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum fun t _ => hf t).trans_eq ?_
    rw [Finset.sum_mul]
    exact Equiv.sum_comp e.symm fun k => β k ^ 2 * C k * Real.sqrt n

/-- Theorem 6, first sentence: the proof of the frozen statement `theorem6`. -/
lemma theorem6_proof {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν]
    (hν : AllMoments ν) (Y : Prog d) :
    ∃ m C : ℝ, ∀ (n : ℕ) (M : SignHadamard n) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : CellModel ν n P),
      (∀ i j, Integrable (fun ω => gauge M (Y.eval M (X.W' ω)) i j) P) ∧
      (∀ i j, |∫ ω, gauge M (Y.eval M (X.W' ω)) i j ∂P| ≤ C) ∧
        ∑ i, ∑ j, ((∫ ω, gauge M (Y.eval M (X.W' ω)) i j ∂P) - m) ^ 2 ≤ C * Real.sqrt n := by
  obtain ⟨J, _, c, D, hD, hexp⟩ := Prog.expansion Y
  choose w hw using fun t => partition_inversion (leafMoment ν (D t).D.lk)
  choose G hG hGe using fun (k : Σ t : J, ((D t).L → (D t).L → Bool)) =>
    LDiagram.quotient (D k.1).D (hD k.1) k.2
  choose a _ C hC using fun k => GDiagram.prop1 (G k).D (hG k)
  obtain ⟨m, B, hB⟩ := combine_bounds
    (fun k : Σ t : J, ((D t).L → (D t).L → Bool) => c k.1 * w k.1 k.2) a C
  refine ⟨m, B, fun n M Ω _ P _ X => ?_⟩
  have hbr := fun t i j => LDiagram.bridge (D t).D ν hν M X i j
  have hint : ∀ t i j, Integrable (fun ω => c t * (D t).evalW M (X.W' ω) i j) P :=
    fun t i j => (hbr t i j).1.const_mul _
  have hfun : ∀ i j, (fun ω => gauge M (Y.eval M (X.W' ω)) i j)
      = fun ω => ∑ t, c t * (D t).evalW M (X.W' ω) i j :=
    fun i j => funext fun ω => hexp n M (X.W' ω) i j
  have hE : ∀ i j, (∫ ω, gauge M (Y.eval M (X.W' ω)) i j ∂P)
      = ∑ k : Σ t : J, ((D t).L → (D t).L → Bool), (c k.1 * w k.1 k.2) * (G k).eval M i j := by
    intro i j
    rw [hfun i j, integral_finsetSum _ fun t _ => hint t i j, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h : (∫ ω, (D t).evalW M (X.W' ω) i j ∂P)
        = ∑ π, w t π * (D t).D.restrictedSum π M i j :=
      (hbr t i j).2.trans (sum_restricted (D t).D _ (w t) (hw t) M i j)
    rw [integral_const_mul, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [hGe ⟨t, π⟩, mul_assoc]
  have h := hB n (fun k => (G k).eval M) (fun k i j => GDiagram.uniform _ (hG k) M i j)
    (fun k => (hC k n M).2)
  refine ⟨fun i j => ?_, fun i j => ?_, ?_⟩
  · rw [hfun i j]
    exact integrable_finsetSum _ fun t _ => hint t i j
  · rw [hE i j]
    exact h.1 i j
  · simp only [hE]
    exact h.2

end
end HadamardRecovery
end
