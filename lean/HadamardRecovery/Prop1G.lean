module

public import Mathlib
public import HadamardRecovery.SqDefs
public import HadamardRecovery.LocalChange
public import HadamardRecovery.Balanced
public import HadamardRecovery.BridgeCut
public import HadamardRecovery.Diagram
public import HadamardRecovery.GDiagramBasic
public import HadamardRecovery.Reductions
public import HadamardRecovery.Uniform
public import HadamardRecovery.Matrix
public import HadamardRecovery.MAINHelpers

/-! Proposition 1 for `GDiagram`, and its transfer to `Diagram`. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

/-- Proposition 1 of Part S for diagrams over arbitrary finite types (in universe 0, so that
the induction can pass to subtypes). -/
theorem GDiagram.prop1 {ρ κ ι : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (hD : D.Admissible) :
    ∃ aD : ℝ, (aD = 0 ∨ aD = 1) ∧ ∃ C : ℝ, ∀ (n : ℕ) (M : SignHadamard n),
      (∀ i j, |D.eval M i j| ≤ 1) ∧ ∑ i, ∑ j, (D.eval M i j - aD) ^ 2 ≤ C * Real.sqrt n := by
  obtain ⟨a, ha, C, hC⟩ := MAIN_aux _ _ _ ρ κ ι D hD rfl rfl rfl
  exact ⟨a, ha, C, fun n M => ⟨fun i j => D.uniform hD M i j, hC n M⟩⟩

/-- Proposition 1 of Part S for `Diagram`, to follow from `GDiagram.prop1` through `toG`. -/
theorem Diagram.prop1_of_G : ∀ D : Diagram, D.Admissible →
    ∃ aD : ℝ, (aD = 0 ∨ aD = 1) ∧ ∃ C : ℝ, ∀ (n : ℕ) (M : SignHadamard n),
      (∀ i j, |D.eval M i j| ≤ 1) ∧ ∑ i, ∑ j, (D.eval M i j - aD) ^ 2 ≤ C * Real.sqrt n := by
  intro D hD
  obtain ⟨a, ha, C, hC⟩ := GDiagram.prop1 D.toG ((Diagram.admissible_toG D).2 hD)
  refine ⟨a, ha, C, fun n M => ?_⟩
  simpa only [Diagram.eval_toG] using hC n M

end
end HadamardRecovery
end
