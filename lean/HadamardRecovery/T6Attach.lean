module

public import Mathlib
public import HadamardRecovery.DHelpers
public import HadamardRecovery.GDiagramBasic
public import HadamardRecovery.T6Route

/-! Route step S3 of Theorem 6 (`paper/squares.tex`, line 44): the two surgeries on decorated
diagrams. Both are instances of one construction, `LDiagram.attach`: a root diagram `R` and a
finite family of diagrams `P k`, where the pin corner of `P k` is glued to the corner
`(r k, c k)` of the root and all other vertices stay fresh. Gluing at the pin takes one child at
the root's pin. Composition takes the single square as root and three children. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

/-! ### Maps of diagrams -/

/-- A map of diagrams: maps of rows, columns and squares that respect the square vertices and
send corners to corners. -/
structure DHom {ρ κ ι ρ' κ' ι' : Type*} (D : GDiagram ρ κ ι) (E : GDiagram ρ' κ' ι') where
  /-- Map of rows. -/
  r : ρ → ρ'
  /-- Map of columns. -/
  c : κ → κ'
  /-- Map of squares. -/
  s : ι → ι'
  hx : ∀ t, E.x (s t) = r (D.x t)
  hy : ∀ t, E.y (s t) = r (D.y t)
  ha : ∀ t, E.a (s t) = c (D.a t)
  hb : ∀ t, E.b (s t) = c (D.b t)
  corner : ∀ u v, D.corner u v = true → E.corner (r u) (c v) = true

namespace DHom

variable {ρ κ ι ρ' κ' ι' : Type*} {D : GDiagram ρ κ ι} {E : GDiagram ρ' κ' ι'}

/-- The map of the transposed diagrams. -/
def transpose (φ : DHom D E) : DHom D.transpose E.transpose where
  r := φ.c
  c := φ.r
  s := φ.s
  hx := φ.ha
  hy := φ.hb
  ha := φ.hx
  hb := φ.hy
  corner := fun v u h => φ.corner u v h

/-- A map of diagrams carries paths of the corner graph to paths. -/
lemma corner_path (φ : DHom D E) {p q : ρ ⊕ κ} (h : Relation.ReflTransGen D.cornerAdj p q) :
    Relation.ReflTransGen E.cornerAdj (Sum.map φ.r φ.c p) (Sum.map φ.r φ.c q) := by
  refine Relation.ReflTransGen.lift (p := E.cornerAdj) (Sum.map φ.r φ.c) (fun a b hab => ?_) _ _ h
  cases a with
  | inl u =>
    cases b with
    | inl u' => exact False.elim hab
    | inr v => exact φ.corner u v hab
  | inr v =>
    cases b with
    | inl u => exact φ.corner u v hab
    | inr v' => exact False.elim hab

/-- A map of diagrams carries paths of a row link to paths of the image row link. -/
lemma rowLink_path (φ : DHom D E) (u : ρ) {p q : κ}
    (h : Relation.ReflTransGen (D.rowLinkAdj u) p q) :
    Relation.ReflTransGen (E.rowLinkAdj (φ.r u)) (φ.c p) (φ.c q) := by
  refine Relation.ReflTransGen.lift (p := E.rowLinkAdj (φ.r u)) φ.c (fun a b hab => ?_) _ _ h
  obtain ⟨t, ht, hab⟩ := hab
  refine ⟨φ.s t, ?_, ?_⟩
  · rw [φ.hx, φ.hy]
    exact ht.imp (congrArg φ.r) (congrArg φ.r)
  · rw [φ.ha, φ.hb]
    exact hab.imp (fun h => ⟨congrArg φ.c h.1, congrArg φ.c h.2⟩)
      (fun h => ⟨congrArg φ.c h.1, congrArg φ.c h.2⟩)

end DHom

/-! ### Connectivity of an amalgam -/

section Amalgam

variable {ρ κ ι ρ0 κ0 ι0 K : Type*} {ρk κk ιk : K → Type*}
  (E : GDiagram ρ κ ι) (R : GDiagram ρ0 κ0 ι0) (P : (k : K) → GDiagram (ρk k) (κk k) (ιk k))
  (φ0 : DHom R E) (φ : (k : K) → DHom (P k) E)

/-- Every row link of an amalgam is connected. -/
lemma link_amalgam (hR : R.Admissible) (hP : ∀ k, (P k).Admissible) (r : K → ρ0) (c : K → κ0)
    (hrc : ∀ k, R.corner (r k) (c k) = true) (hpc : ∀ k, (φ k).c (P k).pc = φ0.c (c k))
    (hcorner : ∀ u v, E.corner u v = true →
      (∃ u0 v0, R.corner u0 v0 = true ∧ φ0.r u0 = u ∧ φ0.c v0 = v) ∨
        ∃ k u0 v0, (P k).corner u0 v0 = true ∧ (φ k).r u0 = u ∧ (φ k).c v0 = v)
    (hvert : ∀ u,
      (∃ u0, φ0.r u0 = u ∧ (∀ u1, φ0.r u1 = u → u1 = u0) ∧
          ∀ k u', (φ k).r u' = u → u' = (P k).pr ∧ r k = u0) ∨
        ∃ k u0, (∀ u1, φ0.r u1 ≠ u) ∧
          ∀ k' u', (φ k').r u' = u → (⟨k', u'⟩ : Σ k, ρk k) = ⟨k, u0⟩) :
    ∀ u p q, E.corner u p = true → E.corner u q = true →
      Relation.ReflTransGen (E.rowLinkAdj u) p q := by
  intro u p q hp hq
  rcases hvert u with ⟨u0, hu0, hinj, hpin⟩ | ⟨k, u0, hnot, huniq⟩
  · have key : ∀ p, E.corner u p = true → ∃ p0, R.corner u0 p0 = true ∧
        Relation.ReflTransGen (E.rowLinkAdj u) p (φ0.c p0) ∧
        Relation.ReflTransGen (E.rowLinkAdj u) (φ0.c p0) p := by
      intro p hp
      rcases hcorner u p hp with ⟨u1, v1, h1, hu1, rfl⟩ | ⟨k, u1, v1, h1, hu1, rfl⟩
      · obtain rfl := hinj u1 hu1
        exact ⟨v1, h1, .refl, .refl⟩
      · obtain ⟨rfl, hr⟩ := hpin k u1 hu1
        refine ⟨c k, hr ▸ hrc k, ?_, ?_⟩
        · have h := (φ k).rowLink_path _
            ((hP k).row_link_conn _ _ _ h1 (hP k).pin_corner)
          rw [hu1, hpc] at h
          exact h
        · have h := (φ k).rowLink_path _
            ((hP k).row_link_conn _ _ _ (hP k).pin_corner h1)
          rw [hu1, hpc] at h
          exact h
    obtain ⟨p0, hp0, hpath, _⟩ := key p hp
    obtain ⟨q0, hq0, _, hpath'⟩ := key q hq
    have h := φ0.rowLink_path _ (hR.row_link_conn _ _ _ hp0 hq0)
    rw [hu0] at h
    exact (hpath.trans h).trans hpath'
  · rcases hcorner u p hp with ⟨u1, _, _, hu1, _⟩ | ⟨k1, u1, v1, h1, hu1, rfl⟩
    · exact absurd hu1 (hnot u1)
    rcases hcorner u q hq with ⟨u2, _, _, hu2, _⟩ | ⟨k2, u2, v2, h2, hu2, rfl⟩
    · exact absurd hu2 (hnot u2)
    have e := (huniq k1 u1 hu1).trans (huniq k2 u2 hu2).symm
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := eq_of_heq he
    have h := (φ k1).rowLink_path _ ((hP k1).row_link_conn _ _ _ h1 h2)
    rw [hu1] at h
    exact h

/-- The corner graph of an amalgam is connected. -/
lemma corner_amalgam (hR : R.Admissible) (hP : ∀ k, (P k).Admissible) (r : K → ρ0)
    (hpr : ∀ k, (φ k).r (P k).pr = φ0.r (r k))
    (hvert : ∀ z : ρ ⊕ κ, (∃ z0, Sum.map φ0.r φ0.c z0 = z) ∨
      ∃ k z', Sum.map (φ k).r (φ k).c z' = z) :
    ∀ p q, Relation.ReflTransGen E.cornerAdj p q := by
  have key : ∀ z, Relation.ReflTransGen E.cornerAdj z (Sum.inl (φ0.r R.pr)) ∧
      Relation.ReflTransGen E.cornerAdj (Sum.inl (φ0.r R.pr)) z := by
    intro z
    rcases hvert z with ⟨z0, rfl⟩ | ⟨k, z', rfl⟩
    · exact ⟨φ0.corner_path (hR.corner_conn z0 (Sum.inl R.pr)),
        φ0.corner_path (hR.corner_conn (Sum.inl R.pr) z0)⟩
    · have e : Sum.map (φ k).r (φ k).c (Sum.inl (P k).pr)
          = Sum.map φ0.r φ0.c (Sum.inl (r k)) := congrArg Sum.inl (hpr k)
      have h1 := (φ k).corner_path ((hP k).corner_conn z' (Sum.inl (P k).pr))
      have h2 := (φ k).corner_path ((hP k).corner_conn (Sum.inl (P k).pr) z')
      rw [e] at h1 h2
      exact ⟨h1.trans (φ0.corner_path (hR.corner_conn (Sum.inl (r k)) (Sum.inl R.pr))),
        (φ0.corner_path (hR.corner_conn (Sum.inl R.pr) (Sum.inl (r k)))).trans h2⟩
  intro p q
  exact (key p).1.trans (key q).2

end Amalgam

/-! ### Vertices of the attached diagram -/

section Vertices

variable {K A : Type*} {B : K → Type*} [∀ k, DecidableEq (B k)]

/-- The vertex of the amalgam that a child vertex `u` of child `k` goes to: the child pin `p k`
goes to the root vertex `a k`, and every other vertex is fresh. -/
def glueV (p : (k : K) → B k) (a : K → A) (k : K) (u : B k) : A ⊕ (Σ k, {u : B k // u ≠ p k}) :=
  if h : u = p k then Sum.inl (a k) else Sum.inr ⟨k, u, h⟩

variable (p : (k : K) → B k) (a : K → A)

lemma glueV_pin (k : K) : glueV p a k (p k) = Sum.inl (a k) := by
  simp [glueV]

lemma glueV_free (k : K) (u : {u : B k // u ≠ p k}) : glueV p a k u.1 = Sum.inr ⟨k, u⟩ := by
  simp [glueV, u.2]

lemma glueV_eq_inl {k : K} {u : B k} {x : A} (h : glueV p a k u = Sum.inl x) :
    u = p k ∧ a k = x := by
  unfold glueV at h
  split_ifs at h with hu
  exact ⟨hu, Sum.inl.inj h⟩

lemma glueV_eq_inr {k k' : K} {u : B k} {w : {u : B k' // u ≠ p k'}}
    (h : glueV p a k u = Sum.inr ⟨k', w⟩) : (⟨k, u⟩ : Σ k, B k) = ⟨k', w.1⟩ := by
  unfold glueV at h
  split_ifs at h with hu
  exact congrArg (fun z : Σ k, {u : B k // u ≠ p k} => (⟨z.1, z.2.1⟩ : Σ k, B k))
    (Sum.inr.inj h)

lemma glueV_vert (u : A ⊕ (Σ k, {u : B k // u ≠ p k})) :
    (∃ u0, Sum.inl u0 = u ∧ (∀ u1, Sum.inl u1 = u → u1 = u0) ∧
        ∀ k u', glueV p a k u' = u → u' = p k ∧ a k = u0) ∨
      ∃ k u0, (∀ u1, Sum.inl u1 ≠ u) ∧
        ∀ k' u', glueV p a k' u' = u → (⟨k', u'⟩ : Σ k, B k) = ⟨k, u0⟩ := by
  rcases u with x | ⟨k, w⟩
  · exact Or.inl ⟨x, rfl, fun _ h => Sum.inl.inj h, fun _ _ h => glueV_eq_inl p a h⟩
  · exact Or.inr ⟨k, w.1, fun _ => Sum.inl_ne_inr, fun _ _ h => glueV_eq_inr p a h⟩

lemma glueV_cover (u : A ⊕ (Σ k, {u : B k // u ≠ p k})) :
    (∃ u0, Sum.inl u0 = u) ∨ ∃ k u', glueV p a k u' = u := by
  rcases u with x | ⟨k, w⟩
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨k, w.1, glueV_free p a k w⟩

end Vertices

/-! ### Sums -/

section Sums

variable {n : ℕ}

/-- A sum pinned at one row and one column, over the free values. -/
lemma sum_pin2 {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (p : α)
    (q : β) (i j : Fin n) (F : (α → Fin n) → (β → Fin n) → ℝ) :
    (∑ σ : α → Fin n, ∑ τ : β → Fin n, if σ p = i ∧ τ q = j then F σ τ else 0)
      = ∑ g : {u // u ≠ p} → Fin n, ∑ h : {v // v ≠ q} → Fin n,
          F (D_ext p i g) (D_ext q j h) := by
  have e : ∀ σ : α → Fin n, (∑ τ : β → Fin n, if σ p = i ∧ τ q = j then F σ τ else 0)
      = if σ p = i then (∑ τ : β → Fin n, if τ q = j then F σ τ else 0) else 0 := by
    intro σ
    by_cases h : σ p = i <;> simp [h]
  rw [Finset.sum_congr rfl fun σ _ => e σ, D_sum_pin p i]
  exact Finset.sum_congr rfl fun g _ => D_sum_pin q j _

/-- A sum over assignments on `A ⊕ Σ k, B k`, split into its parts. -/
lemma sum_split {A K : Type*} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    {B : K → Type*} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    (F : (A ⊕ (Σ k, B k) → Fin n) → ℝ) :
    ∑ f, F f = ∑ a : A → Fin n, ∑ g : (k : K) → B k → Fin n,
      F (Sum.elim a fun x => g x.1 x.2) := by
  let e : (A → Fin n) × ((k : K) → B k → Fin n) ≃ (A ⊕ (Σ k, B k) → Fin n) :=
    { toFun := fun z => Sum.elim z.1 fun x => z.2 x.1 x.2
      invFun := fun f => (fun a => f (Sum.inl a), fun k b => f (Sum.inr ⟨k, b⟩))
      left_inv := fun _ => rfl
      right_inv := fun f => by
        funext x
        rcases x with a | ⟨k, b⟩ <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

/-- A double sum of a product over independent blocks of variables factorizes. -/
lemma sum_sum_prod {K : Type*} [Fintype K] [DecidableEq K] {G H : K → Type*}
    [∀ k, Fintype (G k)] [∀ k, Fintype (H k)] (f : (k : K) → G k → H k → ℝ) :
    (∑ g : (k : K) → G k, ∑ h : (k : K) → H k, ∏ k, f k (g k) (h k))
      = ∏ k, ∑ x, ∑ y, f k x y := by
  rw [Fintype.prod_sum (fun k x => ∑ y, f k x y)]
  exact Finset.sum_congr rfl fun g _ => (Fintype.prod_sum fun k y => f k (g k) y).symm

lemma sum_fin_two (F : (Fin 2 → Fin n) → ℝ) : ∑ σ, F σ = ∑ x, ∑ y, F ![x, y] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin n)).symm, Fintype.sum_prod_type]
  rfl

end Sums

/-! ### The attached diagram -/

namespace LDiagram

variable {d n : ℕ} {ρ0 κ0 ι0 L0 : Type} [Fintype ρ0] [DecidableEq ρ0] [Fintype κ0]
  [DecidableEq κ0] [Fintype ι0] [DecidableEq ι0] [Fintype L0] [DecidableEq L0]
  {K : Type} [Fintype K] [DecidableEq K]

/-- The root `R` with the pin corner of each `P k` glued to the root corner `(r k, c k)`. -/
def attach (R : LDiagram d ρ0 κ0 ι0 L0) (P : K → PackedLDiagram d) (r : K → ρ0) (c : K → κ0) :
    LDiagram d (ρ0 ⊕ (Σ k, {u : (P k).ρ // u ≠ (P k).D.pr}))
      (κ0 ⊕ (Σ k, {v : (P k).κ // v ≠ (P k).D.pc})) (ι0 ⊕ (Σ k, (P k).ι))
      (L0 ⊕ (Σ k, (P k).L)) where
  pr := Sum.inl R.pr
  pc := Sum.inl R.pc
  x := Sum.elim (fun s => Sum.inl (R.x s))
    fun s => glueV (fun k => (P k).D.pr) r s.1 ((P s.1).D.x s.2)
  y := Sum.elim (fun s => Sum.inl (R.y s))
    fun s => glueV (fun k => (P k).D.pr) r s.1 ((P s.1).D.y s.2)
  a := Sum.elim (fun s => Sum.inl (R.a s))
    fun s => glueV (fun k => (P k).D.pc) c s.1 ((P s.1).D.a s.2)
  b := Sum.elim (fun s => Sum.inl (R.b s))
    fun s => glueV (fun k => (P k).D.pc) c s.1 ((P s.1).D.b s.2)
  corner u v := @decide
    ((∃ u0 v0, R.corner u0 v0 = true ∧ Sum.inl u0 = u ∧ Sum.inl v0 = v) ∨
      ∃ k u0 v0, (P k).D.corner u0 v0 = true ∧ glueV (fun k => (P k).D.pr) r k u0 = u ∧
        glueV (fun k => (P k).D.pc) c k v0 = v)
    (Classical.propDecidable _)
  lr := Sum.elim (fun l => Sum.inl (R.lr l))
    fun l => glueV (fun k => (P k).D.pr) r l.1 ((P l.1).D.lr l.2)
  lc := Sum.elim (fun l => Sum.inl (R.lc l))
    fun l => glueV (fun k => (P k).D.pc) c l.1 ((P l.1).D.lc l.2)
  lk := Sum.elim R.lk fun l => (P l.1).D.lk l.2

variable (R : LDiagram d ρ0 κ0 ι0 L0) (P : K → PackedLDiagram d) (r : K → ρ0) (c : K → κ0)

/-- The inclusion of the root. -/
def attachRoot : DHom R.toGDiagram (attach R P r c).toGDiagram where
  r := Sum.inl
  c := Sum.inl
  s := Sum.inl
  hx _ := rfl
  hy _ := rfl
  ha _ := rfl
  hb _ := rfl
  corner u v h := by
    classical
    exact decide_eq_true (Or.inl ⟨u, v, h, rfl, rfl⟩)

/-- The map of child `k` into the attached diagram. -/
def attachChild (k : K) : DHom (P k).D.toGDiagram (attach R P r c).toGDiagram where
  r := glueV (fun k => (P k).D.pr) r k
  c := glueV (fun k => (P k).D.pc) c k
  s s := Sum.inr ⟨k, s⟩
  hx _ := rfl
  hy _ := rfl
  ha _ := rfl
  hb _ := rfl
  corner u v h := by
    classical
    exact decide_eq_true (Or.inr ⟨k, u, v, h, rfl, rfl⟩)

omit [Fintype L0] [DecidableEq L0] [Fintype K] [DecidableEq K] in
/-- Attaching admissible diagrams at corners of an admissible root gives an admissible
diagram: "Attaching a square preserves all link connectivities". -/
lemma attach_admissible (hR : R.Admissible) (hP : ∀ k, (P k).Admissible)
    (hrc : ∀ k, R.corner (r k) (c k) = true) : (attach R P r c).Admissible := by
  have hcorner : ∀ u v, (attach R P r c).corner u v = true →
      (∃ u0 v0, R.corner u0 v0 = true ∧ (attachRoot R P r c).r u0 = u ∧
          (attachRoot R P r c).c v0 = v) ∨
        ∃ k u0 v0, (P k).D.corner u0 v0 = true ∧ (attachChild R P r c k).r u0 = u ∧
          (attachChild R P r c k).c v0 = v :=
    fun _ _ h => @of_decide_eq_true _ (Classical.propDecidable _) h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (attachRoot R P r c).corner _ _ hR.1.pin_corner
  · rintro (s | ⟨k, s⟩)
    · obtain ⟨h1, h2, h3, h4⟩ := hR.1.sq_corners s
      exact ⟨(attachRoot R P r c).corner _ _ h1, (attachRoot R P r c).corner _ _ h2,
        (attachRoot R P r c).corner _ _ h3, (attachRoot R P r c).corner _ _ h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := (hP k).1.sq_corners s
      exact ⟨(attachChild R P r c k).corner _ _ h1, (attachChild R P r c k).corner _ _ h2,
        (attachChild R P r c k).corner _ _ h3, (attachChild R P r c k).corner _ _ h4⟩
  · refine corner_amalgam _ R.toGDiagram (fun k => (P k).D.toGDiagram) (attachRoot R P r c)
      (attachChild R P r c) hR.1 (fun k => (hP k).1) r
      (fun k => glueV_pin (fun k => (P k).D.pr) r k) ?_
    rintro (u | v)
    · rcases glueV_cover (fun k => (P k).D.pr) r u with ⟨u0, h⟩ | ⟨k, u', h⟩
      · exact Or.inl ⟨Sum.inl u0, congrArg Sum.inl h⟩
      · exact Or.inr ⟨k, Sum.inl u', congrArg Sum.inl h⟩
    · rcases glueV_cover (fun k => (P k).D.pc) c v with ⟨v0, h⟩ | ⟨k, v', h⟩
      · exact Or.inl ⟨Sum.inr v0, congrArg Sum.inr h⟩
      · exact Or.inr ⟨k, Sum.inr v', congrArg Sum.inr h⟩
  · exact link_amalgam _ R.toGDiagram (fun k => (P k).D.toGDiagram) (attachRoot R P r c)
      (attachChild R P r c) hR.1 (fun k => (hP k).1) r c hrc
      (fun k => glueV_pin (fun k => (P k).D.pc) c k) hcorner
      (glueV_vert (fun k => (P k).D.pr) r)
  · have hT : ∀ {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
        [Fintype γ] [DecidableEq γ] (D : GDiagram α β γ), D.Admissible → D.transpose.Admissible :=
      fun D h => GDiagram.admissible_transpose D h
    intro v u w hu hw
    refine link_amalgam (attach R P r c).toGDiagram.transpose R.toGDiagram.transpose
      (fun k => (P k).D.toGDiagram.transpose) (attachRoot R P r c).transpose
      (fun k => (attachChild R P r c k).transpose) (hT _ hR.1) (fun k => hT _ (hP k).1) c r hrc
      (fun k => glueV_pin (fun k => (P k).D.pr) r k) ?_
      (glueV_vert (fun k => (P k).D.pc) c) v u w hu hw
    intro v u h
    rcases hcorner u v h with ⟨u0, v0, h0, hu, hv⟩ | ⟨k, u0, v0, h0, hu, hv⟩
    · exact Or.inl ⟨v0, u0, h0, hv, hu⟩
    · exact Or.inr ⟨k, v0, u0, h0, hv, hu⟩
  · rintro (l | ⟨k, l⟩)
    · exact (attachRoot R P r c).corner _ _ (hR.2 l)
    · exact (attachChild R P r c k).corner _ _ ((hP k).2 l)

omit [DecidableEq ι0] [DecidableEq L0] in
/-- The value of the attached diagram: the root diagram sum with the value of child `k` inserted
at the root corner `(r k, c k)`. -/
lemma attach_evalW (M : SignHadamard n) (W : Fin d → Fin n → Fin n → ℝ) (i j : Fin n) :
    (attach R P r c).evalW M W i j
      = (∑ σ : ρ0 → Fin n, ∑ τ : κ0 → Fin n,
          if σ R.pr = i ∧ τ R.pc = j then
            (∏ s, squareSign M (σ (R.x s)) (σ (R.y s)) (τ (R.a s)) (τ (R.b s))) *
              (∏ l, W (R.lk l) (σ (R.lr l)) (τ (R.lc l))) *
              ∏ k, (P k).evalW M W (σ (r k)) (τ (c k)) else 0)
        / (n : ℝ) ^ Fintype.card ι0 := by
  let Q := fun (k : K) (σ : (P k).ρ → Fin n) (τ : (P k).κ → Fin n) =>
    (∏ s, squareSign M (σ ((P k).D.x s)) (σ ((P k).D.y s)) (τ ((P k).D.a s))
        (τ ((P k).D.b s))) *
      ∏ l, W ((P k).D.lk l) (σ ((P k).D.lr l)) (τ ((P k).D.lc l))
  let S := fun (k : K) (v w : Fin n) =>
    ∑ g : {u // u ≠ (P k).D.pr} → Fin n, ∑ h : {u // u ≠ (P k).D.pc} → Fin n,
      Q k (D_ext (P k).D.pr v g) (D_ext (P k).D.pc w h)
  have hchild : ∀ k v w, (P k).evalW M W v w = S k v w / (n : ℝ) ^ Fintype.card (P k).ι := by
    intro k v w
    exact congrArg (· / (n : ℝ) ^ Fintype.card (P k).ι)
      (sum_pin2 (P k).D.pr (P k).D.pc v w (Q k))
  have hrow : ∀ (a : ρ0 → Fin n) (g : (k : K) → {u // u ≠ (P k).D.pr} → Fin n) (k : K)
      (u : (P k).ρ), Sum.elim a (fun x => g x.1 x.2) (glueV (fun k => (P k).D.pr) r k u)
        = D_ext (P k).D.pr (a (r k)) (g k) u := by
    intro a g k u
    unfold glueV D_ext
    split_ifs <;> rfl
  have hcol : ∀ (b : κ0 → Fin n) (h : (k : K) → {u // u ≠ (P k).D.pc} → Fin n) (k : K)
      (v : (P k).κ), Sum.elim b (fun x => h x.1 x.2) (glueV (fun k => (P k).D.pc) c k v)
        = D_ext (P k).D.pc (b (c k)) (h k) v := by
    intro b h k v
    unfold glueV D_ext
    split_ifs <;> rfl
  let I := fun (σ : ρ0 → Fin n) (τ : κ0 → Fin n) =>
    (∏ s, squareSign M (σ (R.x s)) (σ (R.y s)) (τ (R.a s)) (τ (R.b s))) *
      ∏ l, W (R.lk l) (σ (R.lr l)) (τ (R.lc l))
  have hint : ∀ (a : ρ0 → Fin n) (g : (k : K) → {u // u ≠ (P k).D.pr} → Fin n)
      (b : κ0 → Fin n) (h : (k : K) → {v // v ≠ (P k).D.pc} → Fin n),
      (∏ s, squareSign M
          (Sum.elim a (fun x => g x.1 x.2) ((attach R P r c).x s))
          (Sum.elim a (fun x => g x.1 x.2) ((attach R P r c).y s))
          (Sum.elim b (fun x => h x.1 x.2) ((attach R P r c).a s))
          (Sum.elim b (fun x => h x.1 x.2) ((attach R P r c).b s))) *
        ∏ l, W ((attach R P r c).lk l)
          (Sum.elim a (fun x => g x.1 x.2) ((attach R P r c).lr l))
          (Sum.elim b (fun x => h x.1 x.2) ((attach R P r c).lc l))
      = I a b * ∏ k, Q k (D_ext (P k).D.pr (a (r k)) (g k))
          (D_ext (P k).D.pc (b (c k)) (h k)) := by
    intro a g b h
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sigma]
    simp only [attach, Sum.elim_inl, Sum.elim_inr, hrow, hcol, I, Q, Finset.prod_mul_distrib]
    ring
  have htot : (∑ σ : ρ0 ⊕ (Σ k, {u : (P k).ρ // u ≠ (P k).D.pr}) → Fin n,
      ∑ τ : κ0 ⊕ (Σ k, {v : (P k).κ // v ≠ (P k).D.pc}) → Fin n,
        if σ (attach R P r c).pr = i ∧ τ (attach R P r c).pc = j then
          (∏ s, squareSign M (σ ((attach R P r c).x s)) (σ ((attach R P r c).y s))
              (τ ((attach R P r c).a s)) (τ ((attach R P r c).b s))) *
            ∏ l, W ((attach R P r c).lk l) (σ ((attach R P r c).lr l))
              (τ ((attach R P r c).lc l)) else 0)
      = ∑ a : ρ0 → Fin n, ∑ b : κ0 → Fin n,
          if a R.pr = i ∧ b R.pc = j then I a b * ∏ k, S k (a (r k)) (b (c k)) else 0 := by
    rw [sum_split]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun g _ => sum_split _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hpin : ∀ (g : (k : K) → {u // u ≠ (P k).D.pr} → Fin n)
        (h : (k : K) → {v // v ≠ (P k).D.pc} → Fin n),
        (if Sum.elim a (fun x => g x.1 x.2) (attach R P r c).pr = i ∧
          Sum.elim b (fun x => h x.1 x.2) (attach R P r c).pc = j then
        (∏ s, squareSign M
            (Sum.elim a (fun x => g x.1 x.2) ((attach R P r c).x s))
            (Sum.elim a (fun x => g x.1 x.2) ((attach R P r c).y s))
            (Sum.elim b (fun x => h x.1 x.2) ((attach R P r c).a s))
            (Sum.elim b (fun x => h x.1 x.2) ((attach R P r c).b s))) *
          ∏ l, W ((attach R P r c).lk l)
            (Sum.elim a (fun x => g x.1 x.2) ((attach R P r c).lr l))
            (Sum.elim b (fun x => h x.1 x.2) ((attach R P r c).lc l)) else 0)
        = if a R.pr = i ∧ b R.pc = j then
            I a b * ∏ k, Q k (D_ext (P k).D.pr (a (r k)) (g k))
              (D_ext (P k).D.pc (b (c k)) (h k)) else 0 := by
      intro g h
      rw [hint a g b h]
      rfl
    rw [Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => hpin g h]
    by_cases hp : a R.pr = i ∧ b R.pc = j
    · simp only [ite_eq_left hp, ← Finset.mul_sum]
      exact congrArg (I a b * ·) (sum_sum_prod fun k g h =>
        Q k (D_ext (P k).D.pr (a (r k)) g) (D_ext (P k).D.pc (b (c k)) h))
    · simp only [ite_eq_right hp, Finset.sum_const_zero]
  unfold LDiagram.evalW
  rw [htot, Fintype.card_sum, Fintype.card_sigma, pow_add, mul_comm, ← div_div]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [hchild, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, I]
    rw [mul_div_assoc]
  · rw [zero_div]

end LDiagram

/-! ### Gluing and composition -/

/-- Gluing at the pin (route step S3d): "Odd entrywise products expand at the same corner without
a sign" (`paper/squares.tex`, line 44). Two admissible decorated diagrams glued along their pin
corner give an admissible decorated diagram whose value is the product of the two values. -/
theorem PackedLDiagram.glue {d : ℕ} (A B : PackedLDiagram d) (hA : A.Admissible)
    (hB : B.Admissible) :
    ∃ D : PackedLDiagram d, D.Admissible ∧
      ∀ (n : ℕ) (M : SignHadamard n) (W : Fin d → Fin n → Fin n → ℝ) (i j : Fin n),
        D.evalW M W i j = A.evalW M W i j * B.evalW M W i j := by
  let E := LDiagram.attach A.D (fun _ : Unit => B) (fun _ => A.D.pr) (fun _ => A.D.pc)
  refine ⟨⟨_, _, _, _, E⟩, ?_, fun n M W i j => ?_⟩
  · exact LDiagram.attach_admissible A.D _ _ _ hA (fun _ => hB) (fun _ => hA.1.pin_corner)
  · refine (LDiagram.attach_evalW A.D _ _ _ M W i j).trans ?_
    unfold PackedLDiagram.evalW LDiagram.evalW
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with h
    · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_unit, pow_one, h.1, h.2]
    · rw [zero_mul]

/-- The single square `(i, y | j, a)` as a root diagram without leaves: row 0 is `i`, row 1 is
`y`, column 0 is `j` and column 1 is `a`. -/
def rootSquare (d : ℕ) : LDiagram d (Fin 2) (Fin 2) Unit Empty where
  pr := 0
  pc := 0
  x _ := 0
  y _ := 1
  a _ := 0
  b _ := 1
  corner _ _ := true
  lr := Empty.elim
  lc := Empty.elim
  lk := Empty.elim

lemma rootSquare_admissible (d : ℕ) : (rootSquare d).Admissible := by
  have hr : ∀ u : Fin 2, (0 : Fin 2) = u ∨ (1 : Fin 2) = u := by decide
  have h2 : ∀ p q : Fin 2, p ≠ q →
      ((0 : Fin 2) = p ∧ (1 : Fin 2) = q) ∨ ((0 : Fin 2) = q ∧ (1 : Fin 2) = p) := by decide
  refine ⟨⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩, fun l => l.elim⟩
  · rintro (u | v) (u' | v')
    · exact .head (b := Sum.inr 0) rfl (.single rfl)
    · exact .single rfl
    · exact .single rfl
    · exact .head (b := Sum.inl 0) rfl (.single rfl)
  · intro u p q _ _
    by_cases h : p = q
    · subst h
      exact .refl
    · exact .single ⟨(), hr u, h2 p q h⟩
  · intro v u w _ _
    by_cases h : u = w
    · subst h
      exact .refl
    · exact .single ⟨(), hr v, h2 u w h⟩

/-- Composition with a root square (route steps S3b and S3c): "Expanding a cubic matrix product
attaches a square at the current corner, with one fresh row, one fresh column and an expense $1/n$.
Its other three corners carry the three gauged inputs. ... Attaching a square preserves all link
connectivities" (`paper/squares.tex`, line 44). The root square is `(i, y | j, a)`, and the three
children are pinned at its corners `(i, a)`, `(y, a)` and `(y, j)`; this is the
gauge of `triple`. -/
theorem PackedLDiagram.compose {d : ℕ} (A B C : PackedLDiagram d) (hA : A.Admissible)
    (hB : B.Admissible) (hC : C.Admissible) :
    ∃ D : PackedLDiagram d, D.Admissible ∧
      ∀ (n : ℕ) (M : SignHadamard n) (W : Fin d → Fin n → Fin n → ℝ) (i j : Fin n),
        D.evalW M W i j = (∑ y, ∑ a, squareSign M i y j a * A.evalW M W i a *
          B.evalW M W y a * C.evalW M W y j) / n := by
  let E := LDiagram.attach (rootSquare d) ![A, B, C] ![0, 1, 1] ![1, 1, 0]
  refine ⟨⟨_, _, _, _, E⟩, ?_, fun n M W i j => ?_⟩
  · refine LDiagram.attach_admissible _ _ _ _ (rootSquare_admissible d) (fun k => ?_)
      (fun _ => rfl)
    fin_cases k
    exacts [hA, hB, hC]
  · refine (LDiagram.attach_evalW (rootSquare d) _ _ _ M W i j).trans ?_
    rw [Fintype.card_unit, pow_one]
    congr 1
    have e : ∀ (σ τ : Fin 2 → Fin n),
        (if σ (rootSquare d).pr = i ∧ τ (rootSquare d).pc = j then
          (∏ s, squareSign M (σ ((rootSquare d).x s)) (σ ((rootSquare d).y s))
              (τ ((rootSquare d).a s)) (τ ((rootSquare d).b s))) *
            (∏ l, W ((rootSquare d).lk l) (σ ((rootSquare d).lr l))
              (τ ((rootSquare d).lc l))) *
            ∏ k : Fin 3, (![A, B, C] k).evalW M W (σ (![0, 1, 1] k)) (τ (![1, 1, 0] k)) else 0)
        = if σ 0 = i then (if τ 0 = j then
            squareSign M (σ 0) (σ 1) (τ 0) (τ 1) * A.evalW M W (σ 0) (τ 1) *
              B.evalW M W (σ 1) (τ 1) * C.evalW M W (σ 1) (τ 0) else 0) else 0 := by
      intro σ τ
      rw [Fin.prod_univ_three, Fintype.prod_unique, Fintype.prod_empty, mul_one, ← ite_and]
      refine if_congr Iff.rfl ?_ rfl
      change squareSign M (σ 0) (σ 1) (τ 0) (τ 1) *
          (A.evalW M W (σ 0) (τ 1) * B.evalW M W (σ 1) (τ 1) * C.evalW M W (σ 1) (τ 0)) = _
      ring
    rw [Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => e σ τ]
    simp only [sum_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end
end HadamardRecovery
end
