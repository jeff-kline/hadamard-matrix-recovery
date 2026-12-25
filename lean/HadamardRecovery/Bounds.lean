module

public import Mathlib
public import HadamardRecovery.Diagram
public import HadamardRecovery.DHelpers

/-! Parity collapse, transposition, and the conditional diagram bounds C1 and C2. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ}

/-- A4a. Parity collapse. -/
theorem Diagram.eval_eq_homSum (D : Diagram) (M : SignHadamard n) (i j : Fin n) :
    D.eval M i j = D.pattern.homSum M i j / (n : ℝ) ^ D.k := by
  unfold Diagram.eval Pattern.homSum
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have h := D_corner_prod D.toG M (Fin.cons i σ : Fin (D.r + 1) → Fin n)
    (Fin.cons j τ : Fin (D.c + 1) → Fin n)
  refine h.trans ?_
  have hu : ∀ u v, D.toG.odd u v = decide (D.uses u v % 2 = 1) := fun _ _ => rfl
  simp only [hu, Fin.prod_univ_succ, Finset.prod_mul_distrib, Fin.cons_zero, Fin.cons_succ,
    Diagram.pattern]
  ring

lemma squareSign_transpose (M : SignHadamard n) (p q u v : Fin n) :
    squareSign M.transpose p q u v = squareSign M u v p q := by
  change M.H u p * M.H v p * M.H u q * M.H v q = M.H u p * M.H u q * M.H v p * M.H v q
  ring

/-- Transposing both the diagram and the matrix exchanges the pins. -/
theorem Diagram.eval_transpose (D : Diagram) (M : SignHadamard n) (i j : Fin n) :
    D.transpose.eval M.transpose j i = D.eval M i j := by
  unfold Diagram.eval
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
    Finset.prod_congr rfl fun s _ => ?_
  exact squareSign_transpose M _ _ _ _

/-- Transposition preserves admissibility. -/
theorem Diagram.admissible_transpose (D : Diagram) (h : D.Admissible) :
    D.transpose.Admissible := by
  have hadj : ∀ a b, D.cornerAdj a b → D.transpose.cornerAdj (Sum.swap a) (Sum.swap b) := by
    intro a b hab
    rcases a with u | v <;> rcases b with u' | v' <;> exact hab
  have key : ∀ a b, Relation.ReflTransGen D.cornerAdj a b →
      Relation.ReflTransGen D.transpose.cornerAdj (Sum.swap a) (Sum.swap b) := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (hadj _ _ hbc)
  refine ⟨h.pin_corner, ?_, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨h1, h2, h3, h4⟩ := h.sq_corners s
    exact ⟨h1, h3, h2, h4⟩
  · intro p q
    have hc := key _ _ (h.corner_conn (Sum.swap p) (Sum.swap q))
    rcases p with p | p <;> rcases q with q | q <;> exact hc
  · intro u p q hp hq
    exact h.col_link_conn u p q hp hq
  · intro v u w hu hw
    exact h.row_link_conn v u w hu hw

/-- C1. Uniform bound from a selection with gain at least 2e. -/
theorem Diagram.uniform_of_selection (D : Diagram) (ord : Fin D.r ≃ Fin D.r)
    (S : Selection D.pattern.odd ord) (hgain : 2 * ((D.r : ℤ) + D.c - D.k) ≤ S.U.card)
    (M : SignHadamard n) (i j : Fin n) : |D.eval M i j| ≤ 1 := by
  have hn : 0 < n := Fin.pos i
  rw [Diagram.eval_eq_homSum, abs_div,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ D.k)]
  refine (div_le_div_of_nonneg_right (D_homSum_bound D.pattern M hn ord S i j)
    (by positivity)).trans (D_exp_le hn _ _ _ ?_)
  rw [Fintype.card_fin]
  push_cast
  omega

/-- C2. Squared bound from a doubled selection with gain at least 4e + 3. -/
theorem Diagram.sq_of_selection (D : Diagram) {R : ℕ} (ord : Option (Fin D.r ⊕ Fin D.r) ≃ Fin R)
    (S : Selection D.pattern.double ord) (hgain : 4 * ((D.r : ℤ) + D.c - D.k) + 3 ≤ S.U.card)
    (M : SignHadamard n) : ∑ i, ∑ j, (D.eval M i j) ^ 2 ≤ Real.sqrt n := by
  simp only [Diagram.eval_eq_homSum, div_pow, ← Finset.sum_div]
  refine D_sq_bound D.pattern M ord S _ ?_
  simpa only [Fintype.card_fin] using hgain

end
end HadamardRecovery
end
