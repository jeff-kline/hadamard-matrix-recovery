module

public import Mathlib
public import HadamardRecovery.Diagram

/-! Kronecker products of sign Hadamard matrices; diagram values are multiplicative. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n m : ℕ}

lemma sum_fin_mul {β : Type*} [AddCommMonoid β] (F : Fin (n * m) → β) :
    ∑ I, F I = ∑ a, ∑ a', F (finProdFinEquiv (a, a')) := by
  rw [← Equiv.sum_comp finProdFinEquiv F, Fintype.sum_prod_type]

/-- Kronecker product. Index pairs through `finProdFinEquiv`. -/
def SignHadamard.kron (A : SignHadamard n) (B : SignHadamard m) : SignHadamard (n * m) where
  H := fun I J => A.H (finProdFinEquiv.symm I).1 (finProdFinEquiv.symm J).1 *
    B.H (finProdFinEquiv.symm I).2 (finProdFinEquiv.symm J).2
  sign := fun I J => by
    rcases A.sign (finProdFinEquiv.symm I).1 (finProdFinEquiv.symm J).1 with h | h <;>
    rcases B.sign (finProdFinEquiv.symm I).2 (finProdFinEquiv.symm J).2 with g | g <;>
    (rw [h, g]; norm_num)
  rows := fun I J => by
    obtain ⟨⟨x, x'⟩, rfl⟩ := finProdFinEquiv.surjective I
    obtain ⟨⟨y, y'⟩, rfl⟩ := finProdFinEquiv.surjective J
    rw [sum_fin_mul]
    simp only [Equiv.symm_apply_apply]
    calc (∑ a, ∑ a', A.H x a * B.H x' a' * (A.H y a * B.H y' a'))
        = (∑ a, A.H x a * A.H y a) * (∑ a', B.H x' a' * B.H y' a') := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
      _ = _ := by
          rw [A.rows, B.rows]
          simp only [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
          by_cases h : x = y <;> by_cases h' : x' = y' <;> simp [h, h']
  cols := fun I J => by
    obtain ⟨⟨x, x'⟩, rfl⟩ := finProdFinEquiv.surjective I
    obtain ⟨⟨y, y'⟩, rfl⟩ := finProdFinEquiv.surjective J
    rw [sum_fin_mul]
    simp only [Equiv.symm_apply_apply]
    calc (∑ a, ∑ a', A.H a x * B.H a' x' * (A.H a y * B.H a' y'))
        = (∑ a, A.H a x * A.H a y) * (∑ a', B.H a' x' * B.H a' y') := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
      _ = _ := by
          rw [A.cols, B.cols]
          simp only [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
          by_cases h : x = y <;> by_cases h' : x' = y' <;> simp [h, h']

/-- The 1 × 1 matrix [1]. -/
def SignHadamard.one : SignHadamard 1 where
  H := fun _ _ => 1
  sign := fun _ _ => Or.inl rfl
  rows := fun i j => by simp [Subsingleton.elim i j]
  cols := fun a b => by simp [Subsingleton.elim a b]

/-- Kronecker powers. -/
def SignHadamard.kpow (A : SignHadamard n) : (t : ℕ) → SignHadamard (n ^ t)
  | 0 => SignHadamard.one
  | t + 1 => (A.kpow t).kron A

lemma squareSign_fin_one (M : SignHadamard 1) (i j a b : Fin 1) : squareSign M i j a b = 1 := by
  have hj : j = i := Subsingleton.elim _ _
  rw [hj, collapsed_square]

theorem Diagram.eval_one (D : Diagram) (M : SignHadamard 1) (i j : Fin 1) : D.eval M i j = 1 := by
  unfold Diagram.eval
  simp [squareSign_fin_one]

/-- Pairs of labellings are labellings by pairs. -/
def funFinMulEquiv (r n m : ℕ) : (Fin r → Fin n) × (Fin r → Fin m) ≃ (Fin r → Fin (n * m)) where
  toFun p v := finProdFinEquiv (p.1 v, p.2 v)
  invFun σ := (fun v => (finProdFinEquiv.symm (σ v)).1, fun v => (finProdFinEquiv.symm (σ v)).2)
  left_inv p := by
    apply Prod.ext <;> funext v <;> simp only [Equiv.symm_apply_apply]
  right_inv σ := funext fun v => finProdFinEquiv.apply_symm_apply (σ v)

lemma sum_fun_fin_mul {r : ℕ} (F : (Fin r → Fin (n * m)) → ℝ) :
    ∑ σ, F σ = ∑ σ₁ : Fin r → Fin n, ∑ σ₂ : Fin r → Fin m,
      F (fun v => finProdFinEquiv (σ₁ v, σ₂ v)) := by
  rw [← Equiv.sum_comp (funFinMulEquiv r n m) F, Fintype.sum_prod_type]
  rfl

lemma cons_fin_mul {r : ℕ} (i : Fin n) (i' : Fin m) (σ₁ : Fin r → Fin n) (σ₂ : Fin r → Fin m) :
    (Fin.cons (finProdFinEquiv (i, i')) (fun v => finProdFinEquiv (σ₁ v, σ₂ v)) :
        Fin (r + 1) → Fin (n * m))
      = fun v => finProdFinEquiv ((Fin.cons i σ₁ : Fin (r + 1) → Fin n) v,
          (Fin.cons i' σ₂ : Fin (r + 1) → Fin m) v) := by
  funext v
  refine Fin.cases ?_ (fun w => ?_) v
  · simp only [Fin.cons_zero]
  · simp only [Fin.cons_succ]

lemma squareSign_kron (A : SignHadamard n) (B : SignHadamard m)
    (i j a b : Fin n) (i' j' a' b' : Fin m) :
    squareSign (A.kron B) (finProdFinEquiv (i, i')) (finProdFinEquiv (j, j'))
        (finProdFinEquiv (a, a')) (finProdFinEquiv (b, b'))
      = squareSign A i j a b * squareSign B i' j' a' b' := by
  simp only [squareSign, SignHadamard.kron, Equiv.symm_apply_apply]
  ring

theorem Diagram.eval_kron (D : Diagram) (A : SignHadamard n) (B : SignHadamard m)
    (i j : Fin n) (i' j' : Fin m) :
    D.eval (A.kron B) (finProdFinEquiv (i, i')) (finProdFinEquiv (j, j'))
      = D.eval A i j * D.eval B i' j' := by
  unfold Diagram.eval
  rw [div_mul_div_comm, Nat.cast_mul, mul_pow]
  congr 1
  rw [sum_fun_fin_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
  rw [sum_fun_fin_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => ?_
  rw [cons_fin_mul i i' σ₁ σ₂, cons_fin_mul j j' τ₁ τ₂, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => squareSign_kron A B _ _ _ _ _ _ _ _

end
end HadamardRecovery
end
