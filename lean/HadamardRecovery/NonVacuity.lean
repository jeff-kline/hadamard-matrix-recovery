module

public import Mathlib
public import HadamardRecovery.Diagram

/-! Non-vacuity examples for Proposition 1: a sign Hadamard matrix of order two, and two
admissible diagrams, one of constant value one and one of value `1 / n`. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

/-- The sign Hadamard matrix of order two, with its one negative entry at `(1, 1)`. -/
def signHadamardTwo : SignHadamard 2 where
  H := fun i j => if i = 1 ∧ j = 1 then -1 else 1
  sign := fun i j => by
    by_cases h : i = 1 ∧ j = 1
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  rows := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]
  cols := fun a b => by
    fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two]

theorem signHadamard_two_nonempty : Nonempty (SignHadamard 2) := ⟨signHadamardTwo⟩

/-- A diagram all of whose corner pairs are corners has a connected corner graph. -/
lemma cornerConn_of_full (D : Diagram) (h : ∀ u v, D.corner u v = true) (p q) :
    Relation.ReflTransGen D.cornerAdj p q := by
  rcases p with u | u <;> rcases q with w | w
  · exact (Relation.ReflTransGen.single
      (show D.cornerAdj (Sum.inl u) (Sum.inr 0) from h u 0)).tail
      (show D.cornerAdj (Sum.inr 0) (Sum.inl w) from h w 0)
  · exact Relation.ReflTransGen.single (show D.cornerAdj (Sum.inl u) (Sum.inr w) from h u w)
  · exact Relation.ReflTransGen.single (show D.cornerAdj (Sum.inr u) (Sum.inl w) from h w u)
  · exact (Relation.ReflTransGen.single
      (show D.cornerAdj (Sum.inr u) (Sum.inl 0) from h 0 u)).tail
      (show D.cornerAdj (Sum.inl 0) (Sum.inr w) from h 0 w)

/-- One square on rows `0, 1` and columns `0, 1`. -/
def D1 : Diagram where
  r := 1
  c := 1
  k := 1
  x := fun _ => (0 : Fin 2)
  y := fun _ => (1 : Fin 2)
  a := fun _ => (0 : Fin 2)
  b := fun _ => (1 : Fin 2)
  corner := fun _ _ => true

theorem D1_admissible : D1.Admissible := by
  have hmem : ∀ u : Fin 2, (0 : Fin 2) = u ∨ (1 : Fin 2) = u := by decide
  have hedge : ∀ p q : Fin 2, p ≠ q →
      ((0 : Fin 2) = p ∧ (1 : Fin 2) = q) ∨ ((0 : Fin 2) = q ∧ (1 : Fin 2) = p) := by decide
  refine ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, cornerConn_of_full D1 fun _ _ => rfl, ?_, ?_⟩
  · intro u p q _ _
    by_cases h : p = q
    · subst h
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨(0 : Fin 1), hmem u, hedge p q h⟩
  · intro v u w _ _
    by_cases h : u = w
    · subst h
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨(0 : Fin 1), hmem v, hedge u w h⟩

theorem D1_eval {n : ℕ} (M : SignHadamard n) (i j : Fin n) : D1.eval M i j = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hprod : ∀ (σ : Fin D1.r → Fin n) (τ : Fin D1.c → Fin n),
      (∏ s, squareSign M ((Fin.cons i σ : Fin (D1.r + 1) → Fin n) (D1.x s))
                         ((Fin.cons i σ : Fin (D1.r + 1) → Fin n) (D1.y s))
                         ((Fin.cons j τ : Fin (D1.c + 1) → Fin n) (D1.a s))
                         ((Fin.cons j τ : Fin (D1.c + 1) → Fin n) (D1.b s)))
        = M.H i j * M.H i (τ (0 : Fin 1)) * M.H (σ (0 : Fin 1)) j
            * M.H (σ (0 : Fin 1)) (τ (0 : Fin 1)) :=
    fun _ _ => Fin.prod_univ_one _
  have one : ∀ f : Fin n → ℝ, ∑ σ : Fin 1 → Fin n, f (σ 0) = ∑ a, f a := fun f =>
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun _ => rfl
  have hsum : (∑ σ : Fin 1 → Fin n, ∑ τ : Fin 1 → Fin n,
        M.H i j * M.H i (τ 0) * M.H (σ 0) j * M.H (σ 0) (τ 0))
      = ∑ a, ∑ b, M.H i j * M.H i b * M.H a j * M.H a b := by
    refine Eq.trans ?_ (one fun a => ∑ b, M.H i j * M.H i b * M.H a j * M.H a b)
    exact Finset.sum_congr rfl fun σ _ =>
      one fun b => M.H i j * M.H i b * M.H (σ 0) j * M.H (σ 0) b
  have inner : ∀ b, ∑ a, M.H i j * M.H i b * M.H a j * M.H a b
      = M.H i j * M.H i b * (if j = b then (n : ℝ) else 0) := by
    intro b
    rw [← M.cols j b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hH : M.H i j * M.H i j = 1 := by
    rcases M.sign i j with h | h <;> rw [h] <;> norm_num
  unfold Diagram.eval
  simp only [hprod]
  change (∑ σ : Fin 1 → Fin n, ∑ τ : Fin 1 → Fin n,
      M.H i j * M.H i (τ 0) * M.H (σ 0) j * M.H (σ 0) (τ 0)) / (n : ℝ) ^ 1 = 1
  rw [hsum, Finset.sum_comm]
  simp only [inner, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, reduceIte]
  rw [hH, one_mul, pow_one, div_self hn']

/-- One square with both rows and both columns at the pin. -/
def D2 : Diagram where
  r := 0
  c := 0
  k := 1
  x := fun _ => (0 : Fin 1)
  y := fun _ => (0 : Fin 1)
  a := fun _ => (0 : Fin 1)
  b := fun _ => (0 : Fin 1)
  corner := fun _ _ => true

theorem D2_admissible : D2.Admissible := by
  refine ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, cornerConn_of_full D2 fun _ _ => rfl, ?_, ?_⟩
  · intro u p q _ _
    have h : p = q := Subsingleton.elim (α := Fin 1) p q
    subst h
    exact Relation.ReflTransGen.refl
  · intro v u w _ _
    have h : u = w := Subsingleton.elim (α := Fin 1) u w
    subst h
    exact Relation.ReflTransGen.refl

theorem D2_eval {n : ℕ} (M : SignHadamard n) (i j : Fin n) : D2.eval M i j = 1 / (n : ℝ) := by
  have hprod : ∀ (σ : Fin D2.r → Fin n) (τ : Fin D2.c → Fin n),
      (∏ s, squareSign M ((Fin.cons i σ : Fin (D2.r + 1) → Fin n) (D2.x s))
                         ((Fin.cons i σ : Fin (D2.r + 1) → Fin n) (D2.y s))
                         ((Fin.cons j τ : Fin (D2.c + 1) → Fin n) (D2.a s))
                         ((Fin.cons j τ : Fin (D2.c + 1) → Fin n) (D2.b s))) = 1 :=
    fun _ _ => Finset.prod_eq_one fun _ _ => collapsed_square M i j j
  unfold Diagram.eval
  simp only [hprod]
  change (∑ _σ : Fin 0 → Fin n, ∑ _τ : Fin 0 → Fin n, (1 : ℝ)) / (n : ℝ) ^ 1 = 1 / (n : ℝ)
  simp

/-- The hypotheses of `prop1` are satisfied by a diagram with at least one square. -/
theorem prop1_nonvacuous : ∃ D : Diagram, D.Admissible ∧ 0 < D.k :=
  ⟨D1, D1_admissible, Nat.one_pos⟩

end
end HadamardRecovery
end
