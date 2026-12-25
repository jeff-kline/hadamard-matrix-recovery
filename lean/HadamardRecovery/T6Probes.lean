module

public import Mathlib
public import HadamardRecovery.Prop1G
public import HadamardRecovery.T6Defs

/-! Three probes for the Theorem 6 route, all fully proved.

* `probe_prop1_quotient`: Proposition 1 (`GDiagram.prop1`) applies to a diagram whose row type
  is a quotient of a finite type, so the instances for quotient vertex types resolve.
* `probe_cell_factor`: on the cell model, the expectation of a product over all cells of
  monomials in the cell coordinates is the product over cells of single-cell moments under `ν`,
  by `iIndepFun.integral_fun_prod_comp` and the common law.
* `probe_cellModel_nonempty`: every probability law has a cell model, so the hypotheses of the
  frozen statements can be met. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

open MeasureTheory ProbabilityTheory

universe u

/-- Proposition 1 for a diagram on the quotient of a finite row type by a decidable setoid. -/
theorem probe_prop1_quotient {α κ ι : Type} [Fintype α] (s : Setoid α)
    [∀ a b : α, Decidable (a ≈ b)] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (D : GDiagram (Quotient s) κ ι) (hD : D.Admissible) :
    ∃ aD : ℝ, (aD = 0 ∨ aD = 1) ∧ ∃ C : ℝ, ∀ (n : ℕ) (M : SignHadamard n),
      (∀ i j, |D.eval M i j| ≤ 1) ∧ ∑ i, ∑ j, (D.eval M i j - aD) ^ 2 ≤ C * Real.sqrt n :=
  GDiagram.prop1 D hD

/-- Factorization over cells: for exponents `e c a`, the expectation of
`∏ c, ∏ a, (W c a) ^ e c a` is `∏ c, ∫ ∏ a, w a ^ e c a dν`. No integrability is needed. -/
theorem probe_cell_factor {d n : ℕ} {ν : Measure (Fin d → ℝ)} {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} (X : CellModel ν n P) (e : Fin n × Fin n → Fin d → ℕ) :
    (∫ ω, ∏ c, ∏ a, X.W c ω a ^ e c a ∂P) = ∏ c, ∫ w, ∏ a, w a ^ e c a ∂ν := by
  have hm : ∀ c, Measurable (fun w : Fin d → ℝ => ∏ a, w a ^ e c a) := fun c =>
    Finset.measurable_fun_prod (f := fun a (w : Fin d → ℝ) => w a ^ e c a) Finset.univ
      fun a _ => (measurable_pi_apply a).pow_const (e c a)
  have hf : ∀ c, AEStronglyMeasurable (fun w : Fin d → ℝ => ∏ a, w a ^ e c a) (P.map (X.W c)) :=
    fun c => (hm c).aestronglyMeasurable
  refine (X.indep.integral_fun_prod_comp (fun c => (X.meas c).aemeasurable) hf).trans ?_
  refine Finset.prod_congr rfl fun c _ => ?_
  have h := integral_map (X.meas c).aemeasurable (hf c)
  rw [X.law c] at h
  exact h.symm

/-- Non-vacuity of the cell model: every probability law `ν` has a cell model of every order,
on the product space with the coordinate maps. -/
theorem probe_cellModel_nonempty {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν]
    (n : ℕ) : Nonempty (CellModel ν n (Measure.pi (fun _ : Fin n × Fin n => ν))) :=
  ⟨{ W := fun c ω => ω c
     meas := fun c => measurable_pi_apply c
     indep := iIndepFun_pi (X := fun _ w => w) fun _ => aemeasurable_id
     law := fun c => (measurePreserving_eval (fun _ => ν) c).map_eq }⟩

end
end HadamardRecovery
end
