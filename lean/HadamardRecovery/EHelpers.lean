module

public import Mathlib
public import HadamardRecovery.GDiagram

/-! Helpers for the two reductions: the corner product, splitting one label off a sum,
and corners of odd uses. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ} {ρ κ ι : Type*}

lemma E_collapse_self {α : Type*} [DecidableEq α] (x y : α) (h : y ≠ x) :
    GDiagram.collapse x y h x = ⟨y, h⟩ := by
  simp [GDiagram.collapse]

lemma E_collapse_ne {α : Type*} [DecidableEq α] (x y : α) (h : y ≠ x) {u : α} (hu : u ≠ x) :
    GDiagram.collapse x y h u = ⟨u, hu⟩ := by
  simp [GDiagram.collapse, hu]

lemma E_collapse_val {α : Type*} [DecidableEq α] (x y : α) (h : y ≠ x) (u : {u : α // u ≠ x}) :
    GDiagram.collapse x y h u.1 = u :=
  E_collapse_ne x y h u.2

lemma E_rtg_symm {α : Type*} {r : α → α → Prop} (h : ∀ a b, r a b → r b a) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction hab with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (h _ _ hbc) ih

lemma E_rtg_map {α β : Type*} {r : α → α → Prop} {q : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → Relation.ReflTransGen q (f a) (f b)) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen q (f a) (f b) := by
  induction hab with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

lemma E_single {α β : Type*} {r : α → α → Prop} {q : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → q (f a) (f b)) (a b : α) (hab : r a b) :
    Relation.ReflTransGen q (f a) (f b) :=
  .single (h a b hab)

/-- Extend an assignment on the other vertices by the label `t` at `x`. -/
def E_ext {α : Type*} [DecidableEq α] (x : α) (t : Fin n) (r : {u : α // u ≠ x} → Fin n)
    (u : α) : Fin n :=
  if h : u = x then t else r ⟨u, h⟩

lemma E_ext_self {α : Type*} [DecidableEq α] (x : α) (t : Fin n)
    (r : {u : α // u ≠ x} → Fin n) : E_ext x t r x = t := by
  simp [E_ext]

lemma E_ext_ne {α : Type*} [DecidableEq α] (x : α) (t : Fin n)
    (r : {u : α // u ≠ x} → Fin n) {u : α} (hu : u ≠ x) : E_ext x t r u = r ⟨u, hu⟩ := by
  simp [E_ext, hu]

def E_split {α : Type*} [DecidableEq α] (x : α) :
    Fin n × ({u : α // u ≠ x} → Fin n) ≃ (α → Fin n) where
  toFun p := E_ext x p.1 p.2
  invFun σ := (σ x, fun u => σ u.1)
  left_inv p := by
    refine Prod.ext (E_ext_self x p.1 p.2) ?_
    funext u
    exact E_ext_ne x p.1 p.2 u.2
  right_inv σ := by
    funext u
    by_cases h : u = x
    · subst h
      exact E_ext_self _ _ _
    · exact E_ext_ne _ _ _ h

lemma E_sum_split {α : Type*} [Fintype α] [DecidableEq α] (x : α) (G : (α → Fin n) → ℝ) :
    ∑ σ, G σ = ∑ r : {u : α // u ≠ x} → Fin n, ∑ t, G (E_ext x t r) := by
  rw [← Equiv.sum_comp (E_split x) G, Fintype.sum_prod_type_right]
  rfl

lemma E_prod_one [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (M : SignHadamard n) (σ : ρ → Fin n) (τ : κ → Fin n) (p : ρ) (q : κ) :
    ∏ u, ∏ v, M.H (σ u) (τ v) ^ (if p = u ∧ q = v then 1 else 0) = M.H (σ p) (τ q) := by
  rw [Finset.prod_eq_single p]
  · rw [Finset.prod_eq_single q]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  · intro u _ hu
    exact Finset.prod_eq_one fun v _ => by simp [Ne.symm hu]
  · simp

/-- The product of the squares regrouped by corners. -/
lemma E_corner_prod [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] [Fintype ι]
    (D : GDiagram ρ κ ι) (M : SignHadamard n) (σ : ρ → Fin n) (τ : κ → Fin n) :
    ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s))
      = ∏ u, ∏ v, bpow (D.odd u v) (M.H (σ u) (τ v)) := by
  have hpow : ∀ u v, M.H (σ u) (τ v) ^ D.uses u v = bpow (D.odd u v) (M.H (σ u) (τ v)) := by
    intro u v
    have h2 : M.H (σ u) (τ v) ^ 2 = 1 := by
      rcases M.sign (σ u) (τ v) with h | h <;> rw [h] <;> norm_num
    rw [pow_eq_pow_mod _ h2]
    rcases Nat.mod_two_eq_zero_or_one (D.uses u v) with h | h <;> simp [GDiagram.odd, bpow, h]
  simp only [← hpow, GDiagram.uses, ← Finset.prod_pow_eq_pow_sum]
  symm
  refine (Finset.prod_congr rfl fun u _ => Finset.prod_comm).trans (Finset.prod_comm.trans ?_)
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [pow_add, Finset.prod_mul_distrib, E_prod_one]
  rfl

lemma E_corner_of_odd [DecidableEq ρ] [DecidableEq κ] [Fintype ι]
    (D : GDiagram ρ κ ι) (hsq : ∀ s, D.corner (D.x s) (D.a s) = true ∧
      D.corner (D.x s) (D.b s) = true ∧ D.corner (D.y s) (D.a s) = true ∧
      D.corner (D.y s) (D.b s) = true)
    {u : ρ} {v : κ} (h : D.odd u v = true) : D.corner u v = true := by
  by_contra hc
  have h0 : D.uses u v = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hsq s
    have e1 : ¬(D.x s = u ∧ D.a s = v) := fun e => hc (by rw [← e.1, ← e.2]; exact h1)
    have e2 : ¬(D.x s = u ∧ D.b s = v) := fun e => hc (by rw [← e.1, ← e.2]; exact h2)
    have e3 : ¬(D.y s = u ∧ D.a s = v) := fun e => hc (by rw [← e.1, ← e.2]; exact h3)
    have e4 : ¬(D.y s = u ∧ D.b s = v) := fun e => hc (by rw [← e.1, ← e.2]; exact h4)
    simp [e1, e2, e3, e4]
  simp [GDiagram.odd, h0] at h

lemma E_sum_ind {α : Type*} [DecidableEq α] (C : Finset α) (X : Prop) [Decidable X] (t : α) :
    ∑ v ∈ C, (if X ∧ t = v then 1 else 0 : ℕ)
      = (if X then 1 else 0) * (if t ∈ C then 1 else 0) := by
  by_cases hX : X <;> simp [hX]

/-- Handshake at the row `x` over a set of columns. -/
lemma E_sum_uses [DecidableEq ρ] [DecidableEq κ] [Fintype ι]
    (D : GDiagram ρ κ ι) (x : ρ) (C : Finset κ) :
    ∑ v ∈ C, D.uses x v
      = ∑ s, ((if D.x s = x then 1 else 0) + (if D.y s = x then 1 else 0)) *
          ((if D.a s ∈ C then 1 else 0) + (if D.b s ∈ C then 1 else 0)) := by
  unfold GDiagram.uses
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    E_sum_ind, E_sum_ind, E_sum_ind, E_sum_ind]
  ring

end
end HadamardRecovery
end
