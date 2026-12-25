module

public import Mathlib
public import HadamardRecovery.T6Defs

/-! The gauge identities of route step S2 of Theorem 6 (`paper/squares.tex`, lines 4, 5, 15 and
44). All of them follow from $H\circ H=J$. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ}

/-- $H\circ H=J$. -/
lemma H_mul_self (M : SignHadamard n) (i j : Fin n) : M.H i j * M.H i j = 1 := by
  rcases M.sign i j with h | h <;> rw [h] <;> norm_num

/-- $S(H\circ W)=W$. -/
lemma gauge_input (M : SignHadamard n) (W : Fin n → Fin n → ℝ) (i j : Fin n) :
    gauge M (fun i j => M.H i j * W i j) i j = W i j := by
  change M.H i j * (M.H i j * W i j) = W i j
  rw [← mul_assoc, H_mul_self, one_mul]

/-- $S(H)=J$. -/
lemma gauge_self (M : SignHadamard n) (i j : Fin n) : gauge M M.H i j = 1 :=
  H_mul_self M i j

/-- $S(A\circ B\circ C)=S(A)\circ S(B)\circ S(C)$. -/
lemma gauge_odd3 (M : SignHadamard n) (A B C : Fin n → Fin n → ℝ) (i j : Fin n) :
    gauge M (fun i j => A i j * B i j * C i j) i j
      = gauge M A i j * gauge M B i j * gauge M C i j := by
  change M.H i j * (A i j * B i j * C i j)
    = M.H i j * A i j * (M.H i j * B i j) * (M.H i j * C i j)
  have e : M.H i j * A i j * (M.H i j * B i j) * (M.H i j * C i j)
      = M.H i j * (A i j * B i j * C i j) * (M.H i j * M.H i j) := by ring
  rw [e, H_mul_self, mul_one]

/-- The even product rule $S(Y_1)\circ S(Y_2)=S(H\circ Y_1\circ Y_2)$ (route step S6). -/
lemma gauge_even (M : SignHadamard n) (A B : Fin n → Fin n → ℝ) (i j : Fin n) :
    gauge M A i j * gauge M B i j = gauge M (fun i j => M.H i j * A i j * B i j) i j := by
  change M.H i j * A i j * (M.H i j * B i j) = M.H i j * (M.H i j * A i j * B i j)
  ring

/-- The gauge of $AB^\top C/n$ is the average, over a fresh row and column, of the sign of the
square `(i, y | j, a)` times the three gauged inputs. -/
lemma gauge_triple (M : SignHadamard n) (A B C : Fin n → Fin n → ℝ) (i j : Fin n) :
    gauge M (triple A B C) i j
      = (∑ y, ∑ a, squareSign M i y j a * gauge M A i a * gauge M B y a * gauge M C y j) / n := by
  change M.H i j * ((∑ y, ∑ a, A i a * B y a * C y j) / (n : ℝ)) = _
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change M.H i j * (A i a * B y a * C y j)
    = M.H i j * M.H i a * M.H y j * M.H y a * (M.H i a * A i a) * (M.H y a * B y a)
      * (M.H y j * C y j)
  have e : M.H i j * M.H i a * M.H y j * M.H y a * (M.H i a * A i a) * (M.H y a * B y a)
        * (M.H y j * C y j)
      = M.H i j * (A i a * B y a * C y j)
        * ((M.H i a * M.H i a) * (M.H y a * M.H y a) * (M.H y j * M.H y j)) := by ring
  rw [e, H_mul_self, H_mul_self, H_mul_self]
  ring

end
end HadamardRecovery
end
