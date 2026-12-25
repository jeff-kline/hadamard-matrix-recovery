module

public import Mathlib

/-! Finite identities for Part S. The graph reduction and the order count are separate steps. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ}

/-- Both orthogonality relations are recorded so that a diagram may be transposed. -/
structure SignHadamard (n : ℕ) where
  H : Fin n → Fin n → ℝ
  sign : ∀ i j, H i j = 1 ∨ H i j = -1
  rows : ∀ i j, (∑ a, H i a * H j a) = if i = j then (n : ℝ) else 0
  cols : ∀ a b, (∑ i, H i a * H i b) = if a = b then (n : ℝ) else 0

def squareSign (M : SignHadamard n) (i j a b : Fin n) : ℝ :=
  M.H i a * M.H i b * M.H j a * M.H j b

/-- The transpose of a sign Hadamard matrix. -/
def SignHadamard.transpose (M : SignHadamard n) : SignHadamard n where
  H := fun i j => M.H j i
  sign := fun i j => M.sign j i
  rows := M.cols
  cols := M.rows

theorem collapsed_square (M : SignHadamard n) (i a b : Fin n) :
    squareSign M i i a b = 1 := by
  unfold squareSign
  rcases M.sign i a with h | h <;> rcases M.sign i b with g | g <;>
    rw [h, g] <;> norm_num

/-- Sum a degree-two row and one of the free columns. The other column
can be pinned. No injectivity restriction is imposed on the labels. -/
theorem erase_degree_two (M : SignHadamard n) (a : Fin n) (F : Fin n → ℝ) :
    (∑ b, (∑ i, M.H i a * M.H i b) * F b) = (n : ℝ) * F a := by
  simp_rw [M.cols]
  simp [ite_mul]

/-- When the summand is independent of the deleted label, the extra
factor of n cancels exactly one normalization. -/
theorem erase_isolate (hn : 0 < n) (x : ℝ) (k : ℕ) :
    (∑ _i : Fin n, x) / (n : ℝ) ^ (k + 1) = x / (n : ℝ) ^ k := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
  rw [mul_comm ((n : ℝ) ^ k), mul_div_mul_left _ _ hn']

/-- The two free assignments are summed independently, keeping the same pins. -/
theorem double_at_pins {P L : Type*} [Fintype P] [Fintype L] (F : P → L → ℝ) :
    (∑ p, (∑ x, F p x) ^ 2) = ∑ p, ∑ x, ∑ y, F p x * F p y := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- The doubled estimate in the unbalanced case, expressed in integer exponents.
In the balanced case one must supply the extra unit by a graph move. -/
theorem doubled_gain (e r c : ℤ) (h : c < r) :
    4 * e + 3 ≤ 4 * e + 2 * (r - c) + 2 := by omega

/-- The local test in Part S bounds the root loss when the first component
is visited before the root. The graph argument must still establish the test. -/
theorem root_loss (h s b w : ℤ)
    (test : 5 ≤ 2 * (h + 1 - s) + b + min 2 w) :
    (2 * s - 1) - b - min 2 w ≤ 2 * h - 4 := by omega

end
end HadamardRecovery
end
