module

public import Mathlib
public import HadamardRecovery.Squares

/-! Parity patterns: the bipartite record of which corners are used an odd number of times,
with the analytic bounds A1 to A4b stated for them. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ}

/-- `bpow b x = x` if `b`, else `1`. -/
def bpow (b : Bool) (x : ℝ) : ℝ := if b then x else 1

/-- Parity pattern with free rows `ρ` and free columns `κ`. -/
structure Pattern (ρ κ : Type*) where
  /-- odd corner between free row and free column -/
  odd : ρ → κ → Bool
  /-- odd corner (pinned row, free column) -/
  oddPinRow : κ → Bool
  /-- odd corner (free row, pinned column) -/
  oddPinCol : ρ → Bool
  /-- the pinned corner itself is odd -/
  oddPin : Bool

variable {ρ κ : Type*} [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ]

def Pattern.homSum (P : Pattern ρ κ) (M : SignHadamard n) (i j : Fin n) : ℝ :=
  ∑ σ : ρ → Fin n, ∑ τ : κ → Fin n,
    bpow P.oddPin (M.H i j) * (∏ x, bpow (P.oddPinCol x) (M.H (σ x) j)) *
    (∏ a, bpow (P.oddPinRow a) (M.H i (τ a))) *
    ∏ x, ∏ a, bpow (P.odd x a) (M.H (σ x) (τ a))

/-- A selection of free columns, each with a first row in a fixed order of the rows. -/
structure Selection {R : ℕ} (odd : ρ → κ → Bool) (ord : ρ ≃ Fin R) where
  U : Finset κ
  t : κ → ρ
  t_odd : ∀ a ∈ U, odd (t a) a = true
  t_first : ∀ a ∈ U, ∀ x, odd x a = true → ord (t a) ≤ ord x
  two : ∀ x, (U.filter (fun a => t a = x)).card ≤ 2

/-- The doubled, unpinned pattern: two copies glued at the pins, pins now free (`none`). -/
def Pattern.double (P : Pattern ρ κ) : Option (ρ ⊕ ρ) → Option (κ ⊕ κ) → Bool
  | none, none => false
  | none, some (Sum.inl a) => P.oddPinRow a
  | none, some (Sum.inr a) => P.oddPinRow a
  | some (Sum.inl x), none => P.oddPinCol x
  | some (Sum.inr x), none => P.oddPinCol x
  | some (Sum.inl x), some (Sum.inl a) => P.odd x a
  | some (Sum.inr x), some (Sum.inr a) => P.odd x a
  | some (Sum.inl _), some (Sum.inr _) => false
  | some (Sum.inr _), some (Sum.inl _) => false

/-- A1. Column factor bound. -/
theorem col_factor_l2 (M : SignHadamard n) (hn : 0 < n) (G : Fin n → ℝ) (hG : ∀ a, |G a| ≤ 1) :
    ∑ x, ((∑ a, M.H x a * G a) / n) ^ 2 ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∑ x, (∑ a, M.H x a * G a) ^ 2 = n * ∑ a, G a ^ 2 := by
    calc ∑ x, (∑ a, M.H x a * G a) ^ 2
        = ∑ x, ∑ a, ∑ b, (G a * G b) * (M.H x a * M.H x b) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a, ∑ b, (G a * G b) * ∑ x, M.H x a * M.H x b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ = n * ∑ a, G a ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [M.cols]
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
  have hle : ∑ a, G a ^ 2 ≤ (n : ℝ) := by
    calc ∑ a, G a ^ 2 ≤ ∑ _a : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ => (sq_le_one_iff_abs_le_one _).2 (hG a)
      _ = n := by simp
  simp_rw [div_pow]
  rw [← Finset.sum_div, key, div_le_one (by positivity), sq (n : ℝ)]
  exact mul_le_mul_of_nonneg_left hle hn'.le

/-- At most two functions of pointwise L² mass ≤ 1: the Cauchy–Schwarz step of A2. -/
lemma sum_prod_le_of_card_le_two (hn : 0 < n) {ι : Type*} (S : Finset ι) (h : ι → Fin n → ℝ)
    (hS : S.card ≤ 2) (hl : ∀ c ∈ S, ∑ v, h c v ^ 2 ≤ 1) :
    ∑ v, ∏ c ∈ S, h c v ≤ (n : ℝ) / Real.sqrt n ^ S.card := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hc with hc | hc | hc
  · rw [Finset.card_eq_zero] at hc
    subst hc
    simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    simp only [Finset.prod_singleton, Finset.card_singleton, pow_one]
    rw [Real.div_sqrt]
    apply Real.le_sqrt_of_sq_le
    calc (∑ v, h a v) ^ 2
        ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) * ∑ v, h a v ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (n : ℝ) * 1 := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left (hl a (by simp)) (Nat.cast_nonneg _)
      _ = n := mul_one _
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    simp only [Finset.prod_pair hab, Finset.card_pair hab]
    rw [Real.sq_sqrt (Nat.cast_nonneg n), div_self hn'.ne']
    have h1 : (∑ v, h a v * h b v) ^ 2 ≤ 1 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (h a) (h b)).trans ?_
      refine (mul_le_mul (hl a (by simp)) (hl b (by simp))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans ?_
      rw [mul_one]
    exact (le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).1 h1)

/-- A2. Ordered Cauchy–Schwarz. Rows are processed in the order of `Fin R`; a selected
function depends only on rows from its first row on, and has pointwise L² mass ≤ 1 there. -/
theorem ordered_cs (hn : 0 < n) {R : ℕ} {ι : Type*} (U : Finset ι) (t : ι → Fin R)
    (g : ι → (Fin R → Fin n) → ℝ) (g_nonneg : ∀ c σ, 0 ≤ g c σ)
    (g_supp : ∀ c ∈ U, ∀ σ σ' : Fin R → Fin n, (∀ u, t c ≤ u → σ u = σ' u) → g c σ = g c σ')
    (g_l2 : ∀ c ∈ U, ∀ σ, ∑ v : Fin n, (g c (Function.update σ (t c) v)) ^ 2 ≤ 1)
    (two : ∀ s, (U.filter (fun c => t c = s)).card ≤ 2) :
    ∑ σ : Fin R → Fin n, ∏ c ∈ U, g c σ ≤ (n : ℝ) ^ R / Real.sqrt n ^ U.card := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction R generalizing ι U with
  | zero =>
    have hU : U = ∅ := Finset.eq_empty_of_forall_notMem fun c _ => (t c).elim0
    simp [hU]
  | succ R ih =>
    let v₀ : Fin n := ⟨0, hn⟩
    obtain ⟨U0, hU0⟩ : ∃ s, s = U.filter (fun c => t c = 0) := ⟨_, rfl⟩
    obtain ⟨Up, hUp⟩ : ∃ s, s = U.filter (fun c => ¬ t c = 0) := ⟨_, rfl⟩
    have mem0 : ∀ c ∈ U0, c ∈ U ∧ t c = 0 := by
      intro c hc
      rw [hU0] at hc
      exact Finset.mem_filter.1 hc
    have memp : ∀ c ∈ Up, c ∈ U ∧ ¬ t c = 0 := by
      intro c hc
      rw [hUp] at hc
      exact Finset.mem_filter.1 hc
    have hsucc : ∀ c ∈ Up, ∀ u, t c ≤ u → ∃ w : Fin R, u = w.succ := by
      intro c hc u hu
      refine Fin.eq_succ_of_ne_zero fun h => (memp c hc).2 ?_
      rw [h] at hu
      exact Fin.le_zero_iff.1 hu
    have split : ∀ F : (Fin (R + 1) → Fin n) → ℝ,
        ∑ σ, F σ = ∑ σ' : Fin R → Fin n, ∑ v : Fin n, F (Fin.cons v σ') := by
      intro F
      rw [← (Fin.consEquiv (fun _ : Fin (R + 1) => Fin n)).sum_comp F, Fintype.sum_prod_type,
        Finset.sum_comm]
      rfl
    have hconst : ∀ (σ' : Fin R → Fin n) (v : Fin n),
        ∏ c ∈ Up, g c (Fin.cons v σ') = ∏ c ∈ Up, g c (Fin.cons v₀ σ') := by
      intro σ' v
      refine Finset.prod_congr rfl fun c hc => ?_
      refine g_supp c (memp c hc).1 _ _ fun u hu => ?_
      obtain ⟨w, rfl⟩ := hsucc c hc u hu
      simp only [Fin.cons_succ]
    have inner : ∀ σ' : Fin R → Fin n,
        ∑ v, ∏ c ∈ U0, g c (Fin.cons v σ') ≤ (n : ℝ) / Real.sqrt n ^ U0.card := by
      intro σ'
      refine sum_prod_le_of_card_le_two hn U0 (fun c v => g c (Fin.cons v σ')) ?_ ?_
      · rw [hU0]
        exact two 0
      · intro c hc
        have h := g_l2 c (mem0 c hc).1 (Fin.cons v₀ σ')
        rw [(mem0 c hc).2] at h
        simpa only [Fin.update_cons_zero] using h
    have outer : ∑ σ' : Fin R → Fin n, ∏ c ∈ Up, g c (Fin.cons v₀ σ')
        ≤ (n : ℝ) ^ R / Real.sqrt n ^ Up.card := by
      have hne : ∀ c : Up, t c.1 ≠ 0 := fun c => (memp c.1 c.2).2
      have key := ih (ι := Up) Finset.univ (fun c => (t c.1).pred (hne c))
        (fun c σ' => g c.1 (Fin.cons v₀ σ')) (fun c σ' => g_nonneg _ _)
        (by
          intro c _ σ σ' h
          refine g_supp c.1 (memp c.1 c.2).1 _ _ fun u hu => ?_
          obtain ⟨w, rfl⟩ := hsucc c.1 c.2 u hu
          simp only [Fin.cons_succ]
          refine h w ?_
          rw [← Fin.succ_le_succ_iff, Fin.succ_pred]
          exact hu)
        (by
          intro c _ σ
          have h := g_l2 c.1 (memp c.1 c.2).1 (Fin.cons v₀ σ)
          simpa only [Fin.cons_update, Fin.succ_pred] using h)
        (by
          intro s
          refine le_trans (Finset.card_le_card_of_injOn (t := U.filter (fun c => t c = s.succ))
            (fun c : Up => c.1) (fun c hc => ?_) Subtype.val_injective.injOn) (two s.succ)
          have h1 := (Finset.mem_filter.1 hc).2
          refine Finset.mem_filter.2 ⟨(memp c.1 c.2).1, ?_⟩
          rw [← h1]
          exact (Fin.succ_pred _ _).symm)
      rw [Finset.card_univ, Fintype.card_coe] at key
      refine le_trans (le_of_eq ?_) key
      exact Finset.sum_congr rfl fun σ' _ =>
        (Finset.prod_coe_sort Up (fun c => g c (Fin.cons v₀ σ'))).symm
    have hcard : U0.card + Up.card = U.card := by
      have h := Finset.sum_filter_add_sum_filter_not U (fun c => t c = 0) (fun _ => (1 : ℕ))
      rw [hU0, hUp]
      simpa only [← Finset.card_eq_sum_ones] using h
    have hprod : ∀ σ, ∏ c ∈ U, g c σ = (∏ c ∈ U0, g c σ) * ∏ c ∈ Up, g c σ := by
      intro σ
      rw [hU0, hUp]
      exact (Finset.prod_filter_mul_prod_filter_not U (fun c => t c = 0) (fun c => g c σ)).symm
    calc ∑ σ, ∏ c ∈ U, g c σ
        = ∑ σ' : Fin R → Fin n, (∑ v, ∏ c ∈ U0, g c (Fin.cons v σ'))
            * ∏ c ∈ Up, g c (Fin.cons v₀ σ') := by
          rw [split]
          refine Finset.sum_congr rfl fun σ' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [hprod, hconst σ' v]
      _ ≤ ∑ σ' : Fin R → Fin n, ((n : ℝ) / Real.sqrt n ^ U0.card)
            * ∏ c ∈ Up, g c (Fin.cons v₀ σ') :=
          Finset.sum_le_sum fun σ' _ => mul_le_mul_of_nonneg_right (inner σ')
            (Finset.prod_nonneg fun c _ => g_nonneg _ _)
      _ = ((n : ℝ) / Real.sqrt n ^ U0.card)
            * ∑ σ' : Fin R → Fin n, ∏ c ∈ Up, g c (Fin.cons v₀ σ') := by
          rw [Finset.mul_sum]
      _ ≤ ((n : ℝ) / Real.sqrt n ^ U0.card) * ((n : ℝ) ^ R / Real.sqrt n ^ Up.card) :=
          mul_le_mul_of_nonneg_left outer (by positivity)
      _ = (n : ℝ) ^ (R + 1) / Real.sqrt n ^ U.card := by
          rw [← hcard, pow_add, pow_succ]
          ring

/-- A3. Homomorphism bound with bounded external weights. -/
theorem hom_bound (M : SignHadamard n) (hn : 0 < n) {R : ℕ} (odd : ρ → κ → Bool)
    (ord : ρ ≃ Fin R) (S : Selection odd ord)
    (V : (ρ → Fin n) → ℝ) (hV : ∀ σ, |V σ| ≤ 1) (w : κ → Fin n → ℝ) (hw : ∀ a u, |w a u| ≤ 1) :
    |∑ σ : ρ → Fin n, ∑ τ : κ → Fin n,
        V σ * ∏ a, (w a (τ a) * ∏ x, bpow (odd x a) (M.H (σ x) (τ a)))|
      ≤ (n : ℝ) ^ (R + Fintype.card κ) / Real.sqrt n ^ S.U.card := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let φ : (ρ → Fin n) → κ → Fin n → ℝ :=
    fun σ a u => w a u * ∏ x, bpow (odd x a) (M.H (σ x) u)
  let F : κ → (ρ → Fin n) → ℝ := fun a σ => (∑ u, φ σ a u) / n
  have hb : ∀ (b : Bool) (i j : Fin n), |bpow b (M.H i j)| = 1 := by
    intro b i j
    cases b
    · simp [bpow]
    · rcases M.sign i j with h | h <;> simp [bpow, h]
  have hφ : ∀ σ a u, |φ σ a u| ≤ 1 := by
    intro σ a u
    simp only [φ, abs_mul, Finset.abs_prod, hb, Finset.prod_const_one, mul_one]
    exact hw a u
  have hF : ∀ a σ, |F a σ| ≤ 1 := by
    intro a σ
    simp only [F]
    rw [abs_div, Nat.abs_cast, div_le_one hn']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun u _ => hφ σ a u).trans ?_
    simp
  have hsum : ∀ σ : ρ → Fin n,
      ∑ τ : κ → Fin n, V σ * ∏ a, φ σ a (τ a) = V σ * ∏ a, ((n : ℝ) * F a σ) := by
    intro σ
    rw [← Finset.mul_sum, ← Fintype.prod_sum]
    congr 1
    exact Finset.prod_congr rfl fun a _ => (mul_div_cancel₀ _ hn'.ne').symm
  have hterm : ∀ σ : ρ → Fin n, |V σ * ∏ a, ((n : ℝ) * F a σ)|
      ≤ (n : ℝ) ^ Fintype.card κ * ∏ a ∈ S.U, |F a σ| := by
    intro σ
    rw [abs_mul, Finset.abs_prod]
    simp only [abs_mul, Nat.abs_cast, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
    refine (mul_le_of_le_one_left (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _)) (hV σ)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.prod_sdiff (Finset.subset_univ S.U)]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun a _ => hF a σ))
  have hsupp : ∀ a ∈ S.U, ∀ τ τ' : Fin R → Fin n, (∀ u, ord (S.t a) ≤ u → τ u = τ' u) →
      |F a (τ ∘ ord)| = |F a (τ' ∘ ord)| := by
    intro a ha τ τ' h
    have e : ∀ (u : Fin n) (x : ρ),
        bpow (odd x a) (M.H (τ (ord x)) u) = bpow (odd x a) (M.H (τ' (ord x)) u) := by
      intro u x
      cases hx : odd x a
      · simp [bpow]
      · rw [h (ord x) (S.t_first a ha x hx)]
    simp only [F, φ, Function.comp_apply, e]
  have hl2 : ∀ a ∈ S.U, ∀ τ : Fin R → Fin n,
      ∑ v : Fin n, |F a (Function.update τ (ord (S.t a)) v ∘ ord)| ^ 2 ≤ 1 := by
    intro a ha τ
    let G : Fin n → ℝ := fun u =>
      w a u * ∏ x ∈ Finset.univ.erase (S.t a), bpow (odd x a) (M.H (τ (ord x)) u)
    have hG : ∀ u, |G u| ≤ 1 := by
      intro u
      simp only [G, abs_mul, Finset.abs_prod, hb, Finset.prod_const_one, mul_one]
      exact hw a u
    have e : ∀ v : Fin n, F a (Function.update τ (ord (S.t a)) v ∘ ord)
        = (∑ u, M.H v u * G u) / n := by
      intro v
      rw [Function.update_comp_eq_of_injective τ ord.injective]
      simp only [F]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [φ, G]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (S.t a))]
      have h1 : bpow (odd (S.t a) a) (M.H (Function.update (τ ∘ ord) (S.t a) v (S.t a)) u)
          = M.H v u := by
        rw [S.t_odd a ha, Function.update_self]
        rfl
      have h2 : ∏ x ∈ Finset.univ.erase (S.t a),
            bpow (odd x a) (M.H (Function.update (τ ∘ ord) (S.t a) v x) u)
          = ∏ x ∈ Finset.univ.erase (S.t a), bpow (odd x a) (M.H (τ (ord x)) u) := by
        refine Finset.prod_congr rfl fun x hx => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rfl
      rw [h1, h2]
      ring
    simp only [sq_abs, e]
    exact col_factor_l2 M hn G hG
  have htwo : ∀ s : Fin R, (S.U.filter (fun a => ord (S.t a) = s)).card ≤ 2 := by
    intro s
    have h : S.U.filter (fun a => ord (S.t a) = s) = S.U.filter (fun a => S.t a = ord.symm s) :=
      Finset.filter_congr fun a _ => (Equiv.eq_symm_apply ord).symm
    rw [h]
    exact S.two _
  have hcs := ordered_cs hn S.U (fun a => ord (S.t a)) (fun a τ => |F a (τ ∘ ord)|)
    (fun _ _ => abs_nonneg _) hsupp hl2 htwo
  have hre : ∑ σ : ρ → Fin n, ∏ a ∈ S.U, |F a σ|
      = ∑ τ : Fin R → Fin n, ∏ a ∈ S.U, |F a (τ ∘ ord)| :=
    (Equiv.sum_comp (Equiv.arrowCongr ord.symm (Equiv.refl (Fin n)))
      (fun σ => ∏ a ∈ S.U, |F a σ|)).symm
  change |∑ σ : ρ → Fin n, ∑ τ : κ → Fin n, V σ * ∏ a, φ σ a (τ a)| ≤ _
  simp only [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun σ _ => hterm σ).trans ?_
  rw [← Finset.mul_sum, hre]
  refine (mul_le_mul_of_nonneg_left hcs (by positivity)).trans (le_of_eq ?_)
  rw [pow_add]
  ring

/-- Split a sum over assignments on `Option (α ⊕ β)` into the pin and the two copies. -/
lemma sum_option_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : (Option (α ⊕ β) → Fin n) → ℝ) :
    ∑ σ, F σ = ∑ i : Fin n, ∑ s : α → Fin n, ∑ s' : β → Fin n,
      F (fun o => o.elim i (Sum.elim s s')) := by
  let e : Fin n × ((α → Fin n) × (β → Fin n)) ≃ (Option (α ⊕ β) → Fin n) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow α β (Fin n)).symm).trans
      (Equiv.piOptionEquivProd (β := fun _ : Option (α ⊕ β) => Fin n)).symm
  rw [← e.sum_comp F, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ =>
    congrArg F (funext fun o => ?_)
  rcases o with _ | (x | x) <;> rfl

/-- A4b. Doubling identity. -/
theorem sum_sq_homSum (P : Pattern ρ κ) (M : SignHadamard n) :
    ∑ i, ∑ j, (P.homSum M i j) ^ 2
      = ∑ σ : Option (ρ ⊕ ρ) → Fin n, ∑ τ : Option (κ ⊕ κ) → Fin n,
          ∏ x, ∏ a, bpow (P.double x a) (M.H (σ x) (τ a)) := by
  have hf : ∀ y : ℝ, bpow false y = 1 := fun _ => rfl
  rw [sum_option_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have sq_exp : ∀ j, (P.homSum M i j) ^ 2
      = ∑ s : ρ → Fin n, ∑ s' : ρ → Fin n, ∑ t : κ → Fin n, ∑ t' : κ → Fin n,
        (bpow P.oddPin (M.H i j) * (∏ x, bpow (P.oddPinCol x) (M.H (s x) j)) *
          (∏ a, bpow (P.oddPinRow a) (M.H i (t a))) *
          ∏ x, ∏ a, bpow (P.odd x a) (M.H (s x) (t a))) *
        (bpow P.oddPin (M.H i j) * (∏ x, bpow (P.oddPinCol x) (M.H (s' x) j)) *
          (∏ a, bpow (P.oddPinRow a) (M.H i (t' a))) *
          ∏ x, ∏ a, bpow (P.odd x a) (M.H (s' x) (t' a))) := by
    intro j
    rw [sq, Pattern.homSum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => Finset.sum_mul_sum _ _ _ _
  simp only [sq_exp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [sum_option_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun t' _ => ?_
  have hp : bpow P.oddPin (M.H i j) * bpow P.oddPin (M.H i j) = 1 := by
    cases P.oddPin
    · simp [bpow]
    · rcases M.sign i j with h | h <;> simp [bpow, h]
  have key : ∀ p a b c d e f : ℝ, p * p = 1 →
      p * a * b * c * (p * d * e * f) = (a * d) * ((b * c) * (e * f)) := by
    intro p a b c d e f h
    linear_combination (a * b * c * d * e * f) * h
  simp only [Fintype.prod_option, Fintype.prod_sum_type, Option.elim_none, Option.elim_some,
    Sum.elim_inl, Sum.elim_inr, Pattern.double, hf, Finset.prod_const_one, mul_one, one_mul,
    Finset.prod_mul_distrib]
  exact key _ _ _ _ _ _ _ hp

end
end HadamardRecovery
end
