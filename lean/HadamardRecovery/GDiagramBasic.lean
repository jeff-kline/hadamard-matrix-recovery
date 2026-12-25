module

public import Mathlib
public import HadamardRecovery.GDiagram
public import HadamardRecovery.DHelpers

/-! Transfer from `Diagram`, parity collapse, transposition and the conditional bounds for
`GDiagram`. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ} {ρ κ ι : Type*}

/-- Pinning by `Fin.cons` and pinning by a condition on the sum give the same value. -/
theorem Diagram.eval_toG (D : Diagram) (M : SignHadamard n) (i j : Fin n) :
    D.toG.eval M i j = D.eval M i j := by
  change (∑ σ : Fin (D.r + 1) → Fin n, ∑ τ : Fin (D.c + 1) → Fin n,
      if σ 0 = i ∧ τ 0 = j then
        ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0)
      / (n : ℝ) ^ Fintype.card (Fin D.k) = D.eval M i j
  unfold Diagram.eval
  rw [Fintype.card_fin]
  congr 1
  have h : ∀ σ : Fin (D.r + 1) → Fin n,
      (∑ τ : Fin (D.c + 1) → Fin n, if σ 0 = i ∧ τ 0 = j then
          ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0)
        = if σ 0 = i then
            (∑ τ : Fin (D.c + 1) → Fin n, if τ 0 = j then
              ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0)
          else 0 := by
    intro σ
    by_cases hσ : σ 0 = i <;> simp [hσ]
  rw [Finset.sum_congr rfl fun σ _ => h σ, D_sum_pin_fin i]
  exact Finset.sum_congr rfl fun σ _ => D_sum_pin_fin j _

/-- The transfer preserves and reflects admissibility. -/
theorem Diagram.admissible_toG (D : Diagram) : D.toG.Admissible ↔ D.Admissible := by
  have hc : D.toG.cornerAdj = D.cornerAdj := by
    funext a b
    rcases a with u | v <;> rcases b with u' | v' <;> rfl
  have hr : D.toG.rowLinkAdj = D.rowLinkAdj := rfl
  have hk : D.toG.colLinkAdj = D.colLinkAdj := rfl
  constructor
  · intro h
    refine ⟨h.pin_corner, h.sq_corners, ?_, ?_, ?_⟩
    · rw [← hc]
      exact h.corner_conn
    · rw [← hr]
      exact h.row_link_conn
    · rw [← hk]
      exact h.col_link_conn
  · intro h
    refine ⟨h.pin_corner, h.sq_corners, ?_, ?_, ?_⟩
    · rw [hc]
      exact h.corner_conn
    · rw [hr]
      exact h.row_link_conn
    · rw [hk]
      exact h.col_link_conn

/-- Parity collapse. -/
theorem GDiagram.eval_eq_homSum [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (M : SignHadamard n) (i j : Fin n) :
    D.eval M i j = D.pattern.homSum M i j / (n : ℝ) ^ Fintype.card ι := by
  unfold GDiagram.eval Pattern.homSum
  congr 1
  have h : ∀ σ : ρ → Fin n,
      (∑ τ : κ → Fin n, if σ D.pr = i ∧ τ D.pc = j then
          ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0)
        = if σ D.pr = i then
            (∑ τ : κ → Fin n, if τ D.pc = j then
              ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0)
          else 0 := by
    intro σ
    by_cases hσ : σ D.pr = i <;> simp [hσ]
  rw [Finset.sum_congr rfl fun σ _ => h σ, D_sum_pin D.pr i]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [D_sum_pin D.pc j]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [D_corner_prod]
  refine (D_prod_split_two D.pr D.pc _).trans ?_
  simp only [D_ext_pin, D_ext_ne]
  rfl

/-- Transposing both the diagram and the matrix exchanges the pins. -/
theorem GDiagram.eval_transpose [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (M : SignHadamard n) (i j : Fin n) :
    D.transpose.eval M.transpose j i = D.eval M i j := by
  unfold GDiagram.eval
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  refine ite_congr (propext and_comm) (fun _ => ?_) (fun _ => rfl)
  refine Finset.prod_congr rfl fun s _ => ?_
  change M.H (σ (D.x s)) (τ (D.a s)) * M.H (σ (D.y s)) (τ (D.a s))
      * M.H (σ (D.x s)) (τ (D.b s)) * M.H (σ (D.y s)) (τ (D.b s))
    = M.H (σ (D.x s)) (τ (D.a s)) * M.H (σ (D.x s)) (τ (D.b s))
      * M.H (σ (D.y s)) (τ (D.a s)) * M.H (σ (D.y s)) (τ (D.b s))
  ring

/-- Transposition preserves admissibility. -/
theorem GDiagram.admissible_transpose [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (h : D.Admissible) : D.transpose.Admissible := by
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

/-- Every row has even parity degree. -/
theorem GDiagram.pdeg_even [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (u : ρ) : Even (D.pdeg u) := by
  have hand : ∀ (P : Prop) [Decidable P] (q : κ),
      (∑ v, if P ∧ q = v then 1 else 0 : ℕ) = if P then 1 else 0 := by
    intro P _ q
    by_cases h : P <;> simp [h]
  have huses : ∑ v, D.uses u v = 2 * D.occ u := by
    unfold GDiagram.uses GDiagram.occ
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Finset.sum_add_distrib, hand]
    omega
  have hmod : ∑ v, D.uses u v % 2 = D.pdeg u := by
    unfold GDiagram.pdeg
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases Nat.mod_two_eq_zero_or_one (D.uses u v) with h | h <;> simp [GDiagram.odd, h]
  rw [Nat.even_iff, ← hmod, ← Finset.sum_nat_mod, huses]
  omega

/-- C1. Uniform bound from a selection with gain at least 2e. -/
theorem GDiagram.uniform_of_selection [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) {R : ℕ} (ord : {u : ρ // u ≠ D.pr} ≃ Fin R)
    (S : Selection D.pattern.odd ord)
    (hgain : 2 * ((R : ℤ) + Fintype.card {v : κ // v ≠ D.pc} - Fintype.card ι) ≤ S.U.card)
    (M : SignHadamard n) (i j : Fin n) : |D.eval M i j| ≤ 1 := by
  have hn : 0 < n := Fin.pos i
  rw [GDiagram.eval_eq_homSum, abs_div,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ Fintype.card ι)]
  refine (div_le_div_of_nonneg_right (D_homSum_bound D.pattern M hn ord S i j)
    (by positivity)).trans (D_exp_le hn _ _ _ ?_)
  push_cast
  omega

/-- C2. Squared bound from a doubled selection with gain at least 4e + 3. -/
theorem GDiagram.sq_of_selection [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) {R : ℕ}
    (ord : Option ({u : ρ // u ≠ D.pr} ⊕ {u : ρ // u ≠ D.pr}) ≃ Fin R)
    (S : Selection D.pattern.double ord)
    (hgain : 4 * ((Fintype.card {u : ρ // u ≠ D.pr} : ℤ) + Fintype.card {v : κ // v ≠ D.pc}
      - Fintype.card ι) + 3 ≤ S.U.card)
    (M : SignHadamard n) : ∑ i, ∑ j, (D.eval M i j) ^ 2 ≤ Real.sqrt n := by
  simp only [GDiagram.eval_eq_homSum, div_pow, ← Finset.sum_div]
  exact D_sq_bound D.pattern M ord S _ hgain

end
end HadamardRecovery
end
