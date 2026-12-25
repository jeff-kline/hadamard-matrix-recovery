module

public import Mathlib
public import HadamardRecovery.Kron

/-! The tensor-power dichotomy. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n m : ℕ}

/-- Sum of squares over all pins. -/
def Diagram.sqSum (D : Diagram) (M : SignHadamard n) : ℝ := ∑ i, ∑ j, (D.eval M i j) ^ 2

/-- Sum over all pins. -/
def Diagram.totSum (D : Diagram) (M : SignHadamard n) : ℝ := ∑ i, ∑ j, D.eval M i j

theorem Diagram.sqSum_kron (D : Diagram) (A : SignHadamard n) (B : SignHadamard m) :
    D.sqSum (A.kron B) = D.sqSum A * D.sqSum B := by
  unfold Diagram.sqSum
  rw [sum_fin_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [sum_fin_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [Diagram.eval_kron, mul_pow]

theorem Diagram.totSum_kron (D : Diagram) (A : SignHadamard n) (B : SignHadamard m) :
    D.totSum (A.kron B) = D.totSum A * D.totSum B := by
  unfold Diagram.totSum
  rw [sum_fin_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [sum_fin_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [Diagram.eval_kron]

theorem Diagram.sqSum_kpow (D : Diagram) (A : SignHadamard n) (t : ℕ) :
    D.sqSum (A.kpow t) = D.sqSum A ^ t := by
  induction t with
  | zero =>
    change D.sqSum SignHadamard.one = D.sqSum A ^ 0
    rw [pow_zero]
    simp [Diagram.sqSum, Diagram.eval_one]
  | succ t ih =>
    change D.sqSum ((A.kpow t).kron A) = D.sqSum A ^ (t + 1)
    rw [D.sqSum_kron, ih, pow_succ]

theorem Diagram.totSum_kpow (D : Diagram) (A : SignHadamard n) (t : ℕ) :
    D.totSum (A.kpow t) = D.totSum A ^ t := by
  induction t with
  | zero =>
    change D.totSum SignHadamard.one = D.totSum A ^ 0
    rw [pow_zero]
    simp [Diagram.totSum, Diagram.eval_one]
  | succ t ih =>
    change D.totSum ((A.kpow t).kron A) = D.totSum A ^ (t + 1)
    rw [D.totSum_kron, ih, pow_succ]

lemma sqrt_pow_nat (x : ℝ) (hx : 0 ≤ x) (t : ℕ) : Real.sqrt (x ^ t) = Real.sqrt x ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx t), ih]

/-- The tensor-power dichotomy, from the statement of Proposition 1. -/
theorem Diagram.tensor_dichotomy (D : Diagram)
    (h : ∃ aD : ℝ, (aD = 0 ∨ aD = 1) ∧ ∃ C : ℝ, ∀ (n : ℕ) (M : SignHadamard n),
      (∀ i j, |D.eval M i j| ≤ 1) ∧ ∑ i, ∑ j, (D.eval M i j - aD) ^ 2 ≤ C * Real.sqrt n) :
    (∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n), D.eval M i j = 1) ∨
    (∀ (n : ℕ) (M : SignHadamard n), ∑ i, ∑ j, (D.eval M i j) ^ 2 ≤ Real.sqrt n) := by
  obtain ⟨aD, haD, C, hC⟩ := h
  rcases haD with rfl | rfl
  · right
    intro n M
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    change D.sqSum M ≤ Real.sqrt n
    by_contra hcon
    have h1 : 1 < D.sqSum M / Real.sqrt n := (one_lt_div hs).2 (lt_of_not_ge hcon)
    obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt C h1
    have h2 := (hC _ (M.kpow t)).2
    simp only [sub_zero] at h2
    have h3 : D.sqSum M ^ t ≤ C * Real.sqrt n ^ t := by
      rw [← D.sqSum_kpow]
      refine h2.trans_eq ?_
      rw [Nat.cast_pow, sqrt_pow_nat _ (Nat.cast_nonneg n)]
    rw [div_pow, lt_div_iff₀ (pow_pos hs t)] at ht
    linarith
  · left
    intro n M i j
    by_cases hn1 : n = 1
    · subst hn1
      exact D.eval_one M i j
    have hn2 : 2 ≤ n := by
      have := i.pos
      omega
    by_contra hne
    have hle : ∀ (N : ℕ) (M' : SignHadamard N) (a b : Fin N), D.eval M' a b ≤ 1 :=
      fun N M' a b => (le_abs_self _).trans ((hC N M').1 a b)
    have hlt : D.eval M i j < 1 := lt_of_le_of_ne (hle n M i j) hne
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have htot : D.totSum M < (n : ℝ) ^ 2 := by
      have : ∑ a, ∑ b, D.eval M a b < ∑ _a : Fin n, ∑ _b : Fin n, (1 : ℝ) :=
        Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun b _ => hle n M a b)
          ⟨i, Finset.mem_univ _,
            Finset.sum_lt_sum (fun b _ => hle n M i b) ⟨j, Finset.mem_univ _, hlt⟩⟩
      simpa [Diagram.totSum, sq] using this
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = D.totSum M / (n : ℝ) ^ 2 := ⟨_, rfl⟩
    have hμ1 : μ < 1 := by
      rw [hμ]
      exact (div_lt_one (pow_pos hn0 2)).2 htot
    have htotμ : D.totSum M = μ * (n : ℝ) ^ 2 := by
      rw [hμ, div_mul_cancel₀ _ (pow_pos hn0 2).ne']
    have hK : ∃ K : ℕ, ∀ t, K ≤ t → Odd t → μ ^ t ≤ 1 / 2 := by
      rcases le_or_gt μ 0 with h0 | h0
      · exact ⟨0, fun t _ ht => (ht.pow_nonpos h0).trans (by norm_num)⟩
      · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hμ1
        exact ⟨K, fun t ht _ => (pow_le_pow_of_le_one h0.le hμ1.le ht).trans hK.le⟩
    obtain ⟨K, hK⟩ := hK
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt n := ⟨_, rfl⟩
    have hs1 : 1 < s := by
      rw [hs]
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [one_pow]
      exact_mod_cast (show 1 < n by omega)
    have hs0 : 0 < s := lt_trans one_pos hs1
    have hs2 : s ^ 2 = (n : ℝ) := by rw [hs, Real.sq_sqrt hn0.le]
    have hs3 : 1 < s ^ 3 := one_lt_pow₀ hs1 (by norm_num)
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (4 * C) hs3
    obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 2 * (K + L) + 1 := ⟨_, rfl⟩
    have htodd : Odd t := ⟨K + L, ht⟩
    have hμt : μ ^ t ≤ 1 / 2 := hK t (by omega) htodd
    have hLt : (s ^ 3) ^ L ≤ (s ^ 3) ^ t := pow_le_pow_right₀ hs3.le (by omega)
    have h2 := (hC _ (M.kpow t)).2
    have hsqrt : Real.sqrt ((n ^ t : ℕ) : ℝ) = s ^ t := by
      rw [Nat.cast_pow, sqrt_pow_nat _ hn0.le, hs]
    rw [hsqrt] at h2
    have hq : ((n ^ t : ℕ) : ℝ) = (s ^ 2) ^ t := by rw [Nat.cast_pow, hs2]
    have hq0 : (0 : ℝ) < ((n ^ t : ℕ) : ℝ) := by
      rw [hq]
      positivity
    have hT : D.totSum (M.kpow t) = μ ^ t * ((n ^ t : ℕ) : ℝ) ^ 2 := by
      rw [D.totSum_kpow, htotμ, mul_pow, Nat.cast_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 t]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n ^ t) × Fin (n ^ t)))
      (fun _ => (1 : ℝ)) (fun p => 1 - D.eval (M.kpow t) p.1 p.2)
    have hsum : ∑ p : Fin (n ^ t) × Fin (n ^ t), (1 : ℝ) * (1 - D.eval (M.kpow t) p.1 p.2)
        = ((n ^ t : ℕ) : ℝ) ^ 2 - D.totSum (M.kpow t) := by
      rw [Fintype.sum_prod_type]
      simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Diagram.totSum, sq]
    have hone : ∑ _p : Fin (n ^ t) × Fin (n ^ t), (1 : ℝ) ^ 2
        = ((n ^ t : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, one_pow, mul_one, sq]
    have hdev : ∑ p : Fin (n ^ t) × Fin (n ^ t), (1 - D.eval (M.kpow t) p.1 p.2) ^ 2
        = ∑ a, ∑ b, (D.eval (M.kpow t) a b - 1) ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, hone, hdev] at hcs
    have h5 : ((n ^ t : ℕ) : ℝ) ^ 2 / 2 ≤ ((n ^ t : ℕ) : ℝ) ^ 2 - D.totSum (M.kpow t) := by
      have := mul_le_mul_of_nonneg_right hμt (sq_nonneg (((n ^ t : ℕ) : ℝ)))
      rw [hT]
      linarith
    have h6 := (pow_le_pow_left₀ (by positivity) h5 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))
    have h7 : ((n ^ t : ℕ) : ℝ) ^ 2 ≤ 4 * (C * s ^ t) := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hq0 2)
      nlinarith only [h6]
    have h8 : ((n ^ t : ℕ) : ℝ) ^ 2 = (s ^ 3) ^ t * s ^ t := by
      rw [hq]
      simp only [← pow_mul, ← pow_add]
      congr 1
      omega
    have h9 : (s ^ 3) ^ t ≤ 4 * C := by
      refine le_of_mul_le_mul_right ?_ (pow_pos hs0 t)
      rw [← h8, mul_assoc]
      exact h7
    linarith

end
end HadamardRecovery
end
