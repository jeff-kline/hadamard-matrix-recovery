module

public import Mathlib
public import HadamardRecovery.Bounds
public import HadamardRecovery.Matrix
public import HadamardRecovery.Prop1G
public import HadamardRecovery.Tensor

/-! The target statement: Proposition 1 of Part S. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

/-- Proposition 1 of Part S. -/
theorem prop1 (D : Diagram) (hD : D.Admissible) :
    ∃ aD : ℝ, (aD = 0 ∨ aD = 1) ∧ ∃ C : ℝ, ∀ (n : ℕ) (M : SignHadamard n),
      (∀ i j, |D.eval M i j| ≤ 1) ∧ ∑ i, ∑ j, (D.eval M i j - aD) ^ 2 ≤ C * Real.sqrt n := by
  exact Diagram.prop1_of_G D hD

/-- Sharp form of Proposition 1, from Kronecker powers: either the diagram is identically one
for every sign Hadamard matrix, or its squared sum is at most `√n` with constant one. -/
theorem Diagram.prop1_sharp (D : Diagram) (hD : D.Admissible) :
    (∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n), D.eval M i j = 1) ∨
    (∀ (n : ℕ) (M : SignHadamard n), ∑ i, ∑ j, (D.eval M i j) ^ 2 ≤ Real.sqrt n) :=
  Diagram.tensor_dichotomy D (prop1 D hD)

end
end HadamardRecovery
end
