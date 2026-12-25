module

public import Mathlib
public import HadamardRecovery.GDiagram

/-! Helpers: pinned sums, the corner product and the two exponent counts. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ}

/-- Summing over functions with a fixed value at 0 is summing over the tails. -/
lemma D_sum_pin_fin {m : ℕ} (i : Fin n) (F : (Fin (m + 1) → Fin n) → ℝ) :
    (∑ σ : Fin (m + 1) → Fin n, if σ 0 = i then F σ else 0)
      = ∑ σ' : Fin m → Fin n, F (Fin.cons i σ') := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin n)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun σ' _ => ?_
    change (if (Fin.cons i σ' : Fin (m + 1) → Fin n) 0 = i then F (Fin.cons i σ') else 0) = _
    simp only [Fin.cons_zero, ↓reduceIte]
  · intro v _ hv
    refine Finset.sum_eq_zero fun σ' _ => ?_
    change (if (Fin.cons v σ' : Fin (m + 1) → Fin n) 0 = i then F (Fin.cons v σ') else 0) = 0
    simp only [Fin.cons_zero, hv, ↓reduceIte]
  · simp

/-- Extend an assignment off `p` by the value `i` at `p`. -/
def D_ext {α : Type*} [DecidableEq α] (p : α) (i : Fin n) (σ : {u : α // u ≠ p} → Fin n)
    (u : α) : Fin n :=
  if h : u = p then i else σ ⟨u, h⟩

lemma D_ext_pin {α : Type*} [DecidableEq α] (p : α) (i : Fin n)
    (σ : {u : α // u ≠ p} → Fin n) : D_ext p i σ p = i := by
  simp [D_ext]

lemma D_ext_ne {α : Type*} [DecidableEq α] (p : α) (i : Fin n)
    (σ : {u : α // u ≠ p} → Fin n) (u : {u : α // u ≠ p}) : D_ext p i σ u.1 = σ u := by
  simp [D_ext, u.2]

/-- Pinned sum as a sum over the free values. -/
lemma D_sum_pin {α : Type*} [Fintype α] [DecidableEq α] (p : α) (i : Fin n)
    (F : (α → Fin n) → ℝ) :
    (∑ σ : α → Fin n, if σ p = i then F σ else 0)
      = ∑ σ' : {u : α // u ≠ p} → Fin n, F (D_ext p i σ') := by
  have linv : ∀ σ : α → Fin n, σ p = i → D_ext p i (fun u => σ u.1) = σ := by
    intro σ hσ
    funext u
    by_cases h : u = p
    · subst h
      rw [D_ext_pin, hσ]
    · exact D_ext_ne p i _ ⟨u, h⟩
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun σ _ => fun u => σ u.1) (fun σ' _ => D_ext p i σ')
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro σ' _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, D_ext_pin p i σ'⟩
  · intro σ hσ
    exact linv σ (Finset.mem_filter.1 hσ).2
  · intro σ' _
    funext u
    exact D_ext_ne p i σ' u
  · intro σ hσ
    rw [linv σ (Finset.mem_filter.1 hσ).2]

lemma D_prod_split {α : Type*} [Fintype α] [DecidableEq α] (p : α) (f : α → ℝ) :
    ∏ u, f u = f p * ∏ u : {u : α // u ≠ p}, f u.1 := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ p)]
  congr 1
  exact Finset.prod_subtype _ (fun x => by simp) f

lemma D_prod_split_two {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (p : α) (q : β) (g : α → β → ℝ) :
    ∏ u, ∏ v, g u v
      = g p q * (∏ u : {u : α // u ≠ p}, g u.1 q) * (∏ v : {v : β // v ≠ q}, g p v.1)
        * ∏ u : {u : α // u ≠ p}, ∏ v : {v : β // v ≠ q}, g u.1 v.1 := by
  rw [D_prod_split p (fun u => ∏ v, g u v), D_prod_split q (fun v => g p v)]
  simp only [D_prod_split q (fun v => g _ v), Finset.prod_mul_distrib]
  ring

lemma D_prod_single {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : α → β → ℝ) (p : α) (q : β) :
    ∏ u, ∏ v, f u v ^ (if p = u ∧ q = v then 1 else 0) = f p q := by
  rw [Finset.prod_eq_single p, Finset.prod_eq_single q]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · simp
  · intro u _ hu
    exact Finset.prod_eq_one fun v _ => by simp [Ne.symm hu]
  · simp

/-- L1. The product of the square signs is the product over odd corners. -/
lemma D_corner_prod {ρ κ ι : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι) (M : SignHadamard n)
    (σ : ρ → Fin n) (τ : κ → Fin n) :
    ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s))
      = ∏ u, ∏ v, bpow (D.odd u v) (M.H (σ u) (τ v)) := by
  have red : ∀ u v, bpow (D.odd u v) (M.H (σ u) (τ v)) = M.H (σ u) (τ v) ^ D.uses u v := by
    intro u v
    have h2 : M.H (σ u) (τ v) ^ 2 = 1 := by
      rcases M.sign (σ u) (τ v) with h | h <;> rw [h] <;> norm_num
    rw [pow_eq_pow_mod (D.uses u v) h2]
    rcases Nat.mod_two_eq_zero_or_one (D.uses u v) with h | h <;>
      simp [GDiagram.odd, bpow, h]
  simp only [red, GDiagram.uses, ← Finset.prod_pow_eq_pow_sum]
  symm
  calc ∏ u, ∏ v, ∏ s, M.H (σ u) (τ v) ^
          ((if D.x s = u ∧ D.a s = v then 1 else 0) + (if D.x s = u ∧ D.b s = v then 1 else 0) +
           (if D.y s = u ∧ D.a s = v then 1 else 0) + (if D.y s = u ∧ D.b s = v then 1 else 0))
      = ∏ u, ∏ s, ∏ v, M.H (σ u) (τ v) ^
          ((if D.x s = u ∧ D.a s = v then 1 else 0) + (if D.x s = u ∧ D.b s = v then 1 else 0) +
           (if D.y s = u ∧ D.a s = v then 1 else 0) + (if D.y s = u ∧ D.b s = v then 1 else 0)) :=
        Finset.prod_congr rfl fun u _ => Finset.prod_comm
    _ = ∏ s, ∏ u, ∏ v, M.H (σ u) (τ v) ^
          ((if D.x s = u ∧ D.a s = v then 1 else 0) + (if D.x s = u ∧ D.b s = v then 1 else 0) +
           (if D.y s = u ∧ D.a s = v then 1 else 0) + (if D.y s = u ∧ D.b s = v then 1 else 0)) :=
        Finset.prod_comm
    _ = ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) := by
        refine Finset.prod_congr rfl fun s _ => ?_
        simp only [pow_add, Finset.prod_mul_distrib]
        rw [D_prod_single (fun u v => M.H (σ u) (τ v)),
          D_prod_single (fun u v => M.H (σ u) (τ v)),
          D_prod_single (fun u v => M.H (σ u) (τ v)),
          D_prod_single (fun u v => M.H (σ u) (τ v))]
        rfl

lemma D_abs_bpow (M : SignHadamard n) (b : Bool) (i j : Fin n) : |bpow b (M.H i j)| = 1 := by
  cases b
  · simp [bpow]
  · rcases M.sign i j with h | h <;> simp [bpow, h]

/-- The homomorphism bound for a pinned pattern. -/
lemma D_homSum_bound {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : Pattern α β) (M : SignHadamard n) (hn : 0 < n) {R : ℕ} (ord : α ≃ Fin R)
    (S : Selection P.odd ord) (i j : Fin n) :
    |P.homSum M i j| ≤ (n : ℝ) ^ (R + Fintype.card β) / Real.sqrt n ^ S.U.card := by
  have e : P.homSum M i j
      = ∑ σ : α → Fin n, ∑ τ : β → Fin n,
          (bpow P.oddPin (M.H i j) * ∏ x, bpow (P.oddPinCol x) (M.H (σ x) j))
            * ∏ a, (bpow (P.oddPinRow a) (M.H i (τ a))
              * ∏ x, bpow (P.odd x a) (M.H (σ x) (τ a))) := by
    unfold Pattern.homSum
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
    ring
  rw [e]
  refine hom_bound M hn P.odd ord S
    (fun σ => bpow P.oddPin (M.H i j) * ∏ x, bpow (P.oddPinCol x) (M.H (σ x) j)) ?_
    (fun a u => bpow (P.oddPinRow a) (M.H i u)) (fun a u => (D_abs_bpow M _ _ _).le)
  intro σ
  simp [abs_mul, Finset.abs_prod, D_abs_bpow]

lemma D_exp_le (hn : 0 < n) (A k U : ℕ) (h : 2 * ((A : ℤ) - k) ≤ U) :
    (n : ℝ) ^ A / Real.sqrt n ^ U / (n : ℝ) ^ k ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt n := ⟨_, rfl⟩
  have hs1 : (1 : ℝ) ≤ s := hs ▸ Real.le_sqrt_of_sq_le (by rw [one_pow]; exact h1n)
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hs2 : s ^ 2 = n := hs ▸ Real.sq_sqrt (Nat.cast_nonneg n)
  rw [← hs, ← hs2, div_div, div_le_one (by positivity), ← pow_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ hs1 (by omega)

/-- The doubled pattern bound with its exponent count. -/
lemma D_sq_bound {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : Pattern α β) (M : SignHadamard n) {R : ℕ} (ord : Option (α ⊕ α) ≃ Fin R)
    (S : Selection P.double ord) (k : ℕ)
    (hgain : 4 * ((Fintype.card α : ℤ) + Fintype.card β - k) + 3 ≤ S.U.card) :
    (∑ i, ∑ j, (P.homSum M i j) ^ 2) / ((n : ℝ) ^ k) ^ 2 ≤ Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR : R = 2 * Fintype.card α + 1 := by
    have h := Fintype.card_congr ord
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at h
    omega
  have hβ : Fintype.card (Option (β ⊕ β)) = 2 * Fintype.card β + 1 := by
    rw [Fintype.card_option, Fintype.card_sum]
    omega
  have hb : ∑ i, ∑ j, (P.homSum M i j) ^ 2
      ≤ (n : ℝ) ^ (R + Fintype.card (Option (β ⊕ β))) / Real.sqrt n ^ S.U.card := by
    have h := hom_bound M hn P.double ord S (fun _ => 1) (fun _ => by simp)
      (fun _ _ => 1) (fun _ _ => by simp)
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
    rw [sum_sq_homSum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [one_mul]
    exact Finset.prod_comm
  refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
  rw [hβ]
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt n := ⟨_, rfl⟩
  have hs1 : (1 : ℝ) ≤ s := hs ▸ Real.le_sqrt_of_sq_le (by rw [one_pow]; exact h1n)
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hs2 : s ^ 2 = n := hs ▸ Real.sq_sqrt (Nat.cast_nonneg n)
  rw [← hs, ← hs2, div_div, div_le_iff₀ (by positivity), ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_succ']
  exact pow_le_pow_right₀ hs1 (by omega)

end
end HadamardRecovery
end
