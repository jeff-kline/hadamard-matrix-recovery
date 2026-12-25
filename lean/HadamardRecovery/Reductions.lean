module

public import Mathlib
public import HadamardRecovery.GDiagram
public import HadamardRecovery.EHelpers
public import HadamardRecovery.FHelpers

/-! The reductions of a free row of parity degree 2 or 0. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ} {ρ κ ι : Type*}

/-- R1 preserves the value. -/
theorem GDiagram.eval_avgRow [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (x : ρ) (hx : x ≠ D.pr) (a b : κ) (hab : a ≠ b) (hb : b ≠ D.pc)
    (hodd : ∀ v, D.odd x v = true ↔ (v = a ∨ v = b))
    (M : SignHadamard n) (i j : Fin n) :
    (D.avgRow a b hab hb).eval M i j = D.eval M i j := by
  unfold GDiagram.eval
  congr 1
  let S : (ρ → Fin n) → (κ → Fin n) → ℝ := fun σ τ =>
    if σ D.pr = i ∧ τ D.pc = j then
      ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0
  let ψ : κ → {v : κ // v ≠ b} := GDiagram.collapse b a hab
  have hψa : ψ a = ⟨a, hab⟩ := E_collapse_ne b a hab hab
  have hψb : ψ b = ⟨a, hab⟩ := E_collapse_self b a hab
  have hψpc : (D.avgRow a b hab hb).pc = ψ D.pc := (E_collapse_ne b a hab hb.symm).symm
  have hzero : ∀ τ : κ → Fin n, τ a ≠ τ b → ∑ σ, S σ τ = 0 := by
    intro τ hτ
    rw [E_sum_split x (fun σ => S σ τ)]
    refine Finset.sum_eq_zero fun r _ => ?_
    let R : ℝ := ∏ u : {u : ρ // u ≠ x}, ∏ v, bpow (D.odd u.1 v) (M.H (r u) (τ v))
    have hP : ∀ t, ∏ s, squareSign M (E_ext x t r (D.x s)) (E_ext x t r (D.y s))
          (τ (D.a s)) (τ (D.b s)) = (M.H t (τ a) * M.H t (τ b)) * R := by
      intro t
      rw [E_corner_prod D M (E_ext x t r) τ,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
      congr 1
      · have h1 : ∀ v ∈ Finset.univ, v ∉ ({a, b} : Finset κ) →
            bpow (D.odd x v) (M.H (E_ext x t r x) (τ v)) = 1 := by
          intro v _ hv
          cases h : D.odd x v
          · rfl
          · exact absurd ((hodd v).1 h) (by simpa using hv)
        rw [← Finset.prod_subset (Finset.subset_univ {a, b}) h1, Finset.prod_pair hab,
          (hodd a).2 (Or.inl rfl), (hodd b).2 (Or.inr rfl), E_ext_self]
        rfl
      · rw [Finset.prod_subtype (Finset.univ.erase x) (p := fun u => u ≠ x) (by simp)]
        refine Finset.prod_congr rfl fun u _ => ?_
        rw [E_ext_ne x t r u.2]
    have hS : ∀ t, S (E_ext x t r) τ
        = if r ⟨D.pr, hx.symm⟩ = i ∧ τ D.pc = j then (M.H t (τ a) * M.H t (τ b)) * R else 0 := by
      intro t
      simp only [S, hP, E_ext_ne x t r hx.symm]
    simp only [hS]
    by_cases hc : r ⟨D.pr, hx.symm⟩ = i ∧ τ D.pc = j
    · simp only [hc, and_self, reduceIte]
      rw [← Finset.sum_mul, M.cols]
      simp [hτ]
    · simp [hc]
  have hterm : ∀ (σ : ρ → Fin n) (τ' : {v : κ // v ≠ b} → Fin n),
      (if σ (D.avgRow a b hab hb).pr = i ∧ τ' (D.avgRow a b hab hb).pc = j then
          ∏ s, squareSign M (σ ((D.avgRow a b hab hb).x s)) (σ ((D.avgRow a b hab hb).y s))
            (τ' ((D.avgRow a b hab hb).a s)) (τ' ((D.avgRow a b hab hb).b s)) else 0)
        = S σ (τ' ∘ ψ) := by
    intro σ τ'
    rw [hψpc]
    rfl
  calc
    _ = ∑ σ : ρ → Fin n, ∑ τ' : {v : κ // v ≠ b} → Fin n, S σ (τ' ∘ ψ) :=
        Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ' _ => hterm σ τ'
    _ = ∑ τ' : {v : κ // v ≠ b} → Fin n, ∑ σ, S σ (τ' ∘ ψ) := Finset.sum_comm
    _ = ∑ τ ∈ Finset.univ.filter (fun τ : κ → Fin n => τ a = τ b), ∑ σ, S σ τ := by
        refine Finset.sum_nbij' (fun τ' => τ' ∘ ψ) (fun τ v => τ v.1) ?_ ?_ ?_ ?_ ?_
        · intro τ' _
          simp [hψa, hψb]
        · intro τ _
          exact Finset.mem_univ _
        · intro τ' _
          funext v
          exact congrArg τ' (E_collapse_val b a hab v)
        · intro τ hτ
          have hτ' : τ a = τ b := (Finset.mem_filter.1 hτ).2
          funext v
          by_cases hv : v = b
          · subst hv
            simp only [Function.comp_apply, hψb]
            exact hτ'
          · simp only [Function.comp_apply, ψ, E_collapse_ne b a hab hv]
        · intro τ' _
          rfl
    _ = ∑ τ : κ → Fin n, ∑ σ, S σ τ :=
        Finset.sum_filter_of_ne fun τ _ h => by
          by_contra hc
          exact h (hzero τ hc)
    _ = ∑ σ, ∑ τ, S σ τ := Finset.sum_comm

/-- R1 preserves admissibility. -/
theorem GDiagram.admissible_avgRow [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (x : ρ) (hx : x ≠ D.pr) (a b : κ) (hab : a ≠ b) (hb : b ≠ D.pc)
    (hodd : ∀ v, D.odd x v = true ↔ (v = a ∨ v = b))
    (hD : D.Admissible) : (D.avgRow a b hab hb).Admissible := by
  have _ := hx
  let ψ : κ → {v : κ // v ≠ b} := GDiagram.collapse b a hab
  have hψb : ψ b = ⟨a, hab⟩ := E_collapse_self b a hab
  have hψv : ∀ v : {v : κ // v ≠ b}, ψ v.1 = v := fun v => E_collapse_val b a hab v
  have hcor : ∀ u (v : {v : κ // v ≠ b}), (D.avgRow a b hab hb).corner u v = true ↔
      (D.corner u v.1 = true ∨ (v.1 = a ∧ D.corner u b = true)) := by
    intro u v
    simp [GDiagram.avgRow]
  have hc1 : ∀ u v, D.corner u v = true → (D.avgRow a b hab hb).corner u (ψ v) = true := by
    intro u v h
    rw [hcor]
    by_cases hv : v = b
    · subst hv
      rw [hψb]
      exact Or.inr ⟨rfl, h⟩
    · simp only [ψ, E_collapse_ne b a hab hv]
      exact Or.inl h
  have hcol : ∀ v p q, D.colLinkAdj v p q → (D.avgRow a b hab hb).colLinkAdj (ψ v) p q := by
    rintro v p q ⟨s, hs, h⟩
    exact ⟨s, hs.imp (congrArg ψ) (congrArg ψ), h⟩
  have hxa : D.corner x a = true := E_corner_of_odd D hD.sq_corners ((hodd a).2 (Or.inl rfl))
  have hxb : D.corner x b = true := E_corner_of_odd D hD.sq_corners ((hodd b).2 (Or.inr rfl))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcor]
    exact Or.inl hD.pin_corner
  · intro s
    obtain ⟨h1, h2, h3, h4⟩ := hD.sq_corners s
    exact ⟨hc1 _ _ h1, hc1 _ _ h2, hc1 _ _ h3, hc1 _ _ h4⟩
  · intro p q
    have hf : ∀ p q, D.cornerAdj p q →
        (D.avgRow a b hab hb).cornerAdj (Sum.map id ψ p) (Sum.map id ψ q) := by
      intro p q h
      rcases p with u | v <;> rcases q with u' | v'
      · exact h.elim
      · exact hc1 u v' h
      · exact hc1 u' v h
      · exact h.elim
    have hg : ∀ p : ρ ⊕ {v : κ // v ≠ b}, Sum.map id ψ (Sum.map id Subtype.val p) = p := by
      intro p
      rcases p with u | v
      · rfl
      · exact congrArg Sum.inr (hψv v)
    have h := E_rtg_map (Sum.map id ψ) (E_single (Sum.map id ψ) hf)
      (hD.corner_conn (Sum.map id Subtype.val p) (Sum.map id Subtype.val q))
    rwa [hg, hg] at h
  · intro u p q hp hq
    have hpre : ∀ v, (D.avgRow a b hab hb).corner u v = true →
        ∃ v0, D.corner u v0 = true ∧ ψ v0 = v := by
      intro v hv
      rcases (hcor u v).1 hv with h | ⟨h1, h2⟩
      · exact ⟨v.1, h, hψv v⟩
      · exact ⟨b, h2, hψb.trans (Subtype.ext h1.symm)⟩
    obtain ⟨p0, hp0, rfl⟩ := hpre p hp
    obtain ⟨q0, hq0, rfl⟩ := hpre q hq
    have hf : ∀ p q, D.rowLinkAdj u p q → (D.avgRow a b hab hb).rowLinkAdj u (ψ p) (ψ q) := by
      rintro p q ⟨s, hs, h⟩
      refine ⟨s, hs, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg ψ h1, congrArg ψ h2⟩
      · exact Or.inr ⟨congrArg ψ h1, congrArg ψ h2⟩
    exact E_rtg_map ψ (E_single ψ hf) (hD.row_link_conn u p0 q0 hp0 hq0)
  · intro v u w hu hw
    have hlift : ∀ v0, ψ v0 = v → ∀ p q, D.corner p v0 = true → D.corner q v0 = true →
        Relation.ReflTransGen ((D.avgRow a b hab hb).colLinkAdj v) p q := by
      intro v0 hv0 p q hp hq
      subst hv0
      exact E_rtg_map id (E_single id (hcol v0)) (hD.col_link_conn v0 p q hp hq)
    by_cases hv : v.1 = a
    · have key : ∀ z, (D.avgRow a b hab hb).corner z v = true →
          ∃ v0, ψ v0 = v ∧ D.corner z v0 = true ∧ D.corner x v0 = true := by
        intro z hz
        rcases (hcor z v).1 hz with h | ⟨_, h2⟩
        · exact ⟨v.1, hψv v, h, by rw [hv]; exact hxa⟩
        · exact ⟨b, hψb.trans (Subtype.ext hv.symm), h2, hxb⟩
      obtain ⟨v1, e1, c1, d1⟩ := key u hu
      obtain ⟨v2, e2, c2, d2⟩ := key w hw
      exact (hlift v1 e1 u x c1 d1).trans (hlift v2 e2 x w d2 c2)
    · have key : ∀ z, (D.avgRow a b hab hb).corner z v = true → D.corner z v.1 = true := by
        intro z hz
        rcases (hcor z v).1 hz with h | ⟨h1, _⟩
        · exact h
        · exact absurd h1 hv
      exact hlift v.1 (hψv v) u w (key u hu) (key w hw)

/-- A free row shares a square with a different row. -/
theorem GDiagram.exists_merge_square [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (hD : D.Admissible) (x : ρ) (hx : D.pr ≠ x) :
    ∃ s0 y, y ≠ x ∧ ((D.x s0 = x ∧ D.y s0 = y) ∨ (D.x s0 = y ∧ D.y s0 = x)) := by
  exact F_exists_merge_square D hD x hx

/-- R2 preserves the value. -/
theorem GDiagram.eval_mergeRow [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (x y : ρ) (hxy : y ≠ x) (hx : D.pr ≠ x) (s0 : ι)
    (hiso : ∀ v, D.odd x v = false)
    (hs0 : (D.x s0 = x ∧ D.y s0 = y) ∨ (D.x s0 = y ∧ D.y s0 = x))
    (M : SignHadamard n) (i j : Fin n) :
    (D.mergeRow x y hxy hx s0).eval M i j = D.eval M i j := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := i.isLt; omega)
  let S : (ρ → Fin n) → (κ → Fin n) → ℝ := fun σ τ =>
    if σ D.pr = i ∧ τ D.pc = j then
      ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0
  let S' : ({u : ρ // u ≠ x} → Fin n) → (κ → Fin n) → ℝ := fun r τ =>
    if r (D.mergeRow x y hxy hx s0).pr = i ∧ τ (D.mergeRow x y hxy hx s0).pc = j then
      ∏ s, squareSign M (r ((D.mergeRow x y hxy hx s0).x s))
        (r ((D.mergeRow x y hxy hx s0).y s)) (τ ((D.mergeRow x y hxy hx s0).a s))
        (τ ((D.mergeRow x y hxy hx s0).b s)) else 0
  let ψ : ρ → {u : ρ // u ≠ x} := GDiagram.collapse x y hxy
  have hψx : ψ x = ⟨y, hxy⟩ := E_collapse_self x y hxy
  have hψy : ψ y = ⟨y, hxy⟩ := E_collapse_ne x y hxy hxy
  have hψpr : ψ D.pr = ⟨D.pr, hx⟩ := E_collapse_ne x y hxy hx
  have hext : ∀ r : {u : ρ // u ≠ x} → Fin n, E_ext x (r ⟨y, hxy⟩) r = r ∘ ψ := by
    intro r
    funext u
    by_cases hu : u = x
    · subst hu
      rw [E_ext_self, Function.comp_apply, hψx]
    · rw [E_ext_ne x _ r hu, Function.comp_apply]
      exact congrArg r (E_collapse_ne x y hxy hu).symm
  have hind : ∀ t r τ, S (E_ext x t r) τ = S (r ∘ ψ) τ := by
    intro t r τ
    have hP : ∏ s, squareSign M (E_ext x t r (D.x s)) (E_ext x t r (D.y s))
          (τ (D.a s)) (τ (D.b s))
        = ∏ s, squareSign M ((r ∘ ψ) (D.x s)) ((r ∘ ψ) (D.y s)) (τ (D.a s)) (τ (D.b s)) := by
      rw [← hext r, E_corner_prod D M (E_ext x t r) τ,
        E_corner_prod D M (E_ext x (r ⟨y, hxy⟩) r) τ]
      refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
      by_cases hu : u = x
      · subst hu
        rw [hiso v]
        rfl
      · rw [E_ext_ne x t r hu, E_ext_ne x _ r hu]
    have hpin : E_ext x t r D.pr = (r ∘ ψ) D.pr := by
      rw [E_ext_ne x t r hx, Function.comp_apply, hψpr]
    simp only [S, hP, hpin]
  have hred : ∀ r τ, S (r ∘ ψ) τ = S' r τ := by
    intro r τ
    have h0 : squareSign M ((r ∘ ψ) (D.x s0)) ((r ∘ ψ) (D.y s0)) (τ (D.a s0)) (τ (D.b s0))
        = 1 := by
      have e : (r ∘ ψ) (D.x s0) = (r ∘ ψ) (D.y s0) := by
        rcases hs0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp only [Function.comp_apply, h1, h2, hψx, hψy]
      rw [e]
      exact collapsed_square M _ _ _
    have hP : ∏ s, squareSign M ((r ∘ ψ) (D.x s)) ((r ∘ ψ) (D.y s)) (τ (D.a s)) (τ (D.b s))
        = ∏ s : {s : ι // s ≠ s0}, squareSign M ((r ∘ ψ) (D.x s.1)) ((r ∘ ψ) (D.y s.1))
            (τ (D.a s.1)) (τ (D.b s.1)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0), h0, one_mul,
        Finset.prod_subtype (Finset.univ.erase s0) (p := fun s => s ≠ s0) (by simp)]
    have hpin : (r ∘ ψ) D.pr = r ⟨D.pr, hx⟩ := by
      rw [Function.comp_apply, hψpr]
    simp only [S, hP, hpin]
    rfl
  have hnum : ∑ σ, ∑ τ, S σ τ = (n : ℝ) * ∑ r, ∑ τ, S' r τ := by
    rw [E_sum_split x (fun σ => ∑ τ, S σ τ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have e : ∀ t, ∑ τ, S (E_ext x t r) τ = ∑ τ, S' r τ := fun t =>
      Finset.sum_congr rfl fun τ _ => (hind t r τ).trans (hred r τ)
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcard : Fintype.card {s : ι // s ≠ s0} + 1 = Fintype.card ι := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe s0)
    rwa [Fintype.card_option] at h
  change (∑ r, ∑ τ, S' r τ) / (n : ℝ) ^ Fintype.card {s : ι // s ≠ s0}
    = (∑ σ, ∑ τ, S σ τ) / (n : ℝ) ^ Fintype.card ι
  rw [hnum, ← hcard, pow_succ, mul_comm (n : ℝ), mul_div_mul_right _ _ hn]

/-- R2 preserves admissibility. -/
theorem GDiagram.admissible_mergeRow [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (x y : ρ) (hxy : y ≠ x) (hx : D.pr ≠ x) (s0 : ι)
    (hiso : ∀ v, D.odd x v = false)
    (hs0 : (D.x s0 = x ∧ D.y s0 = y) ∨ (D.x s0 = y ∧ D.y s0 = x))
    (hD : D.Admissible) : (D.mergeRow x y hxy hx s0).Admissible := by
  classical
  let ψ : ρ → {u : ρ // u ≠ x} := GDiagram.collapse x y hxy
  have hψx : ψ x = ⟨y, hxy⟩ := E_collapse_self x y hxy
  have hψy : ψ y = ⟨y, hxy⟩ := E_collapse_ne x y hxy hxy
  have hψu : ∀ u : {u : ρ // u ≠ x}, ψ u.1 = u := fun u => E_collapse_val x y hxy u
  have hψz : ∀ z, z = x ∨ z = y → ψ z = ⟨y, hxy⟩ := by
    rintro z (rfl | rfl)
    · exact hψx
    · exact hψy
  have hrows : (D.x s0 = x ∨ D.x s0 = y) ∧ (D.y s0 = x ∨ D.y s0 = y) := by
    rcases hs0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1, Or.inr h2⟩
    · exact ⟨Or.inr h1, Or.inl h2⟩
  have hcor : ∀ (u : {u : ρ // u ≠ x}) v, (D.mergeRow x y hxy hx s0).corner u v = true ↔
      (D.corner u.1 v = true ∨ (u.1 = y ∧ D.corner x v = true)) := by
    intro u v
    simp [GDiagram.mergeRow]
  have hc2 : ∀ u v, D.corner u v = true → (D.mergeRow x y hxy hx s0).corner (ψ u) v = true := by
    intro u v h
    rw [hcor]
    by_cases hu : u = x
    · subst hu
      rw [hψx]
      exact Or.inr ⟨rfl, h⟩
    · simp only [ψ, E_collapse_ne x y hxy hu]
      exact Or.inl h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcor]
    exact Or.inl hD.pin_corner
  · intro s
    obtain ⟨h1, h2, h3, h4⟩ := hD.sq_corners s.1
    exact ⟨hc2 _ _ h1, hc2 _ _ h2, hc2 _ _ h3, hc2 _ _ h4⟩
  · intro p q
    have hf : ∀ p q, D.cornerAdj p q →
        (D.mergeRow x y hxy hx s0).cornerAdj (Sum.map ψ id p) (Sum.map ψ id q) := by
      intro p q h
      rcases p with u | v <;> rcases q with u' | v'
      · exact h.elim
      · exact hc2 u v' h
      · exact hc2 u' v h
      · exact h.elim
    have hg : ∀ p : {u : ρ // u ≠ x} ⊕ κ, Sum.map ψ id (Sum.map Subtype.val id p) = p := by
      intro p
      rcases p with u | v
      · exact congrArg Sum.inl (hψu u)
      · rfl
    have h := E_rtg_map (Sum.map ψ id) (E_single (Sum.map ψ id) hf)
      (hD.corner_conn (Sum.map Subtype.val id p) (Sum.map Subtype.val id q))
    rwa [hg, hg] at h
  · intro u p q hp hq
    by_cases hu : u.1 = y
    · have hu' : u = ⟨y, hxy⟩ := Subtype.ext hu
      subst hu'
      let L := (D.mergeRow x y hxy hx s0).rowLinkAdj ⟨y, hxy⟩
      have hLs : ∀ p q, L p q → L q p := by
        rintro p q ⟨s, hs, h⟩
        exact ⟨s, hs, h.symm⟩
      have hstep : ∀ z, z = x ∨ z = y → ∀ s, s ≠ s0 → (D.x s = z ∨ D.y s = z) →
          ∀ p q, ((D.a s = p ∧ D.b s = q) ∨ (D.a s = q ∧ D.b s = p)) → L p q := by
        intro z hz s hs hsz p q h
        refine ⟨⟨s, hs⟩, ?_, h⟩
        exact hsz.imp (fun e => (congrArg ψ e).trans (hψz z hz))
          (fun e => (congrArg ψ e).trans (hψz z hz))
      have hz0 : ∀ z, z = x ∨ z = y → D.corner z (D.a s0) = true ∧ D.corner z (D.b s0) = true := by
        intro z hz
        obtain ⟨h1, h2, h3, h4⟩ := hD.sq_corners s0
        have e : z = D.x s0 ∨ z = D.y s0 := by
          rcases hs0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hz with rfl | rfl
          · exact Or.inl e1.symm
          · exact Or.inr e2.symm
          · exact Or.inr e2.symm
          · exact Or.inl e1.symm
        rcases e with rfl | rfl
        · exact ⟨h1, h2⟩
        · exact ⟨h3, h4⟩
      have hab : Relation.ReflTransGen L (D.a s0) (D.b s0) := by
        by_contra hnot
        let C : Finset κ := Finset.univ.filter (fun v => Relation.ReflTransGen L (D.a s0) v)
        have hC : ∀ v, v ∈ C ↔ Relation.ReflTransGen L (D.a s0) v := by
          intro v
          simp [C]
        have haC : D.a s0 ∈ C := (hC _).2 .refl
        have hbC : D.b s0 ∉ C := fun h => hnot ((hC _).1 h)
        have htot : Even (∑ v ∈ C, D.uses x v) := by
          refine Finset.even_sum _ fun v _ => ?_
          have h : ¬(D.uses x v % 2 = 1) := of_decide_eq_false (hiso v)
          rw [Nat.even_iff]
          omega
        rw [E_sum_uses, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s0)] at htot
        have h0 : ((if D.x s0 = x then 1 else 0) + (if D.y s0 = x then 1 else 0)) *
            ((if D.a s0 ∈ C then 1 else 0) + (if D.b s0 ∈ C then 1 else 0)) = 1 := by
          rcases hs0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hxy, haC, hbC]
        have hrest : Even (∑ s ∈ Finset.univ.erase s0,
            ((if D.x s = x then 1 else 0) + (if D.y s = x then 1 else 0)) *
              ((if D.a s ∈ C then 1 else 0) + (if D.b s ∈ C then 1 else 0))) := by
          refine Finset.even_sum _ fun s hs => ?_
          have hs' : s ≠ s0 := Finset.ne_of_mem_erase hs
          by_cases hsx : D.x s = x ∨ D.y s = x
          · have h1 : L (D.a s) (D.b s) :=
              hstep x (Or.inl rfl) s hs' hsx _ _ (Or.inl ⟨rfl, rfl⟩)
            have hiff : D.a s ∈ C ↔ D.b s ∈ C := by
              rw [hC, hC]
              exact ⟨fun h => h.tail h1, fun h => h.tail (hLs _ _ h1)⟩
            refine Even.mul_left ?_ _
            simp only [hiff]
            exact ⟨_, rfl⟩
          · obtain ⟨h1, h2⟩ := not_or.1 hsx
            simp [h1, h2]
        rw [h0] at htot
        obtain ⟨k, hk⟩ := htot
        obtain ⟨m, hm⟩ := hrest
        omega
      have hlink : ∀ z, z = x ∨ z = y → ∀ p q, D.rowLinkAdj z p q →
          Relation.ReflTransGen L p q := by
        rintro z hz p q ⟨s, hsz, h⟩
        by_cases hs : s = s0
        · subst hs
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]
            exact hab
          · rw [← h1, ← h2]
            exact E_rtg_symm hLs hab
        · exact .single (hstep z hz s hs hsz p q h)
      have hto : ∀ v, (D.mergeRow x y hxy hx s0).corner ⟨y, hxy⟩ v = true →
          Relation.ReflTransGen L v (D.a s0) := by
        intro v hv
        have hz : ∃ z, (z = x ∨ z = y) ∧ D.corner z v = true := by
          rcases (hcor _ v).1 hv with h | ⟨_, h⟩
          · exact ⟨y, Or.inr rfl, h⟩
          · exact ⟨x, Or.inl rfl, h⟩
        obtain ⟨z, hz, hzv⟩ := hz
        exact E_rtg_map id (hlink z hz)
          (hD.row_link_conn z v (D.a s0) hzv (hz0 z hz).1)
      exact (hto p hp).trans (E_rtg_symm hLs (hto q hq))
    · have key : ∀ v, (D.mergeRow x y hxy hx s0).corner u v = true → D.corner u.1 v = true := by
        intro v hv
        rcases (hcor u v).1 hv with h | ⟨h1, _⟩
        · exact h
        · exact absurd h1 hu
      have hne : ∀ z, z = x ∨ z = y → z ≠ u.1 := by
        rintro z (rfl | rfl) h
        · exact u.2 h.symm
        · exact hu h.symm
      have hf : ∀ p q, D.rowLinkAdj u.1 p q → (D.mergeRow x y hxy hx s0).rowLinkAdj u p q := by
        rintro p q ⟨s, hsu, h⟩
        have hs : s ≠ s0 := by
          rintro rfl
          rcases hsu with e | e
          · exact hne _ hrows.1 e
          · exact hne _ hrows.2 e
        refine ⟨⟨s, hs⟩, ?_, h⟩
        exact hsu.imp (fun e => (congrArg ψ e).trans (hψu u)) (fun e => (congrArg ψ e).trans (hψu u))
      exact E_rtg_map id (E_single id hf) (hD.row_link_conn u.1 p q (key p hp) (key q hq))
  · intro v u w hu hw
    have hpre : ∀ z : {u : ρ // u ≠ x}, (D.mergeRow x y hxy hx s0).corner z v = true →
        ∃ z0, D.corner z0 v = true ∧ ψ z0 = z := by
      intro z hz
      rcases (hcor z v).1 hz with h | ⟨h1, h2⟩
      · exact ⟨z.1, h, hψu z⟩
      · exact ⟨x, h2, hψx.trans (Subtype.ext h1.symm)⟩
    obtain ⟨u0, hu0, rfl⟩ := hpre u hu
    obtain ⟨w0, hw0, rfl⟩ := hpre w hw
    have hf : ∀ p q, D.colLinkAdj v p q →
        Relation.ReflTransGen ((D.mergeRow x y hxy hx s0).colLinkAdj v) (ψ p) (ψ q) := by
      rintro p q ⟨s, hsv, h⟩
      by_cases hs : s = s0
      · subst hs
        have e : ψ p = ψ q := by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2, hψz _ hrows.1, hψz _ hrows.2]
          · rw [← h1, ← h2, hψz _ hrows.1, hψz _ hrows.2]
        rw [e]
      · refine .single ⟨⟨s, hs⟩, hsv, ?_⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg ψ h1, congrArg ψ h2⟩
        · exact Or.inr ⟨congrArg ψ h1, congrArg ψ h2⟩
    exact E_rtg_map ψ hf (hD.col_link_conn v u0 w0 hu0 hw0)

end
end HadamardRecovery
end
