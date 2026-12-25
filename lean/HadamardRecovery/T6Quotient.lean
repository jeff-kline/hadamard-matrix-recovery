module

public import Mathlib
public import HadamardRecovery.CUTHelpers
public import HadamardRecovery.T6Attach

/-! Route step S5 of Theorem 6 (`paper/squares.tex`, line 44): the quotient of a decorated
diagram by a relation on its leaves. Rows and columns are identified by the equivalences that the
related leaves generate; the squares are unchanged. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

/-- A sum over the functions that respect `r` is a sum over the functions on `Quot r`. -/
lemma sum_quot {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] (r : α → α → Prop)
    [Fintype (Quot r)] [DecidableEq (Quot r)]
    [DecidablePred fun σ : α → β => ∀ a b, r a b → σ a = σ b]
    (F : (α → β) → ℝ) :
    (∑ σ : α → β, if ∀ a b, r a b → σ a = σ b then F σ else 0)
      = ∑ g : Quot r → β, F (g ∘ Quot.mk r) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun σ h => Quot.lift σ (Finset.mem_filter.1 h).2)
    (fun g _ => g ∘ Quot.mk r) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro g _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a b h => congrArg g (Quot.sound h)⟩
  · intro σ _
    rfl
  · intro g _
    funext q
    induction q using Quot.ind
    rfl
  · intro σ _
    rfl

/-- Row links stay connected after rows and columns are identified along corners: "Identifying two
corners preserves connected links since each pair of united links shares the opposite neighbor
after the identifications" (`paper/squares.tex`, line 44). -/
lemma merge_link {ρ κ ι ρ' κ' ι' : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [DecidableEq κ] [Fintype ι] [DecidableEq ι] (E : GDiagram ρ κ ι) (G : GDiagram ρ' κ' ι')
    (φ : DHom E G) (hE : E.Admissible) (R : ρ → ρ → Prop)
    (hR : ∀ u1 u2, R u1 u2 → φ.r u1 = φ.r u2 ∧
      ∃ p1 p2, E.corner u1 p1 = true ∧ E.corner u2 p2 = true ∧ φ.c p1 = φ.c p2)
    (hfib : ∀ u1 u2, φ.r u1 = φ.r u2 → Relation.EqvGen R u1 u2)
    (hcorner : ∀ u v, G.corner u v = true →
      ∃ u0 v0, E.corner u0 v0 = true ∧ φ.r u0 = u ∧ φ.c v0 = v) :
    ∀ u p q, G.corner u p = true → G.corner u q = true →
      Relation.ReflTransGen (G.rowLinkAdj u) p q := by
  have same : ∀ u p q, E.corner u p = true → E.corner u q = true →
      Relation.ReflTransGen (G.rowLinkAdj (φ.r u)) (φ.c p) (φ.c q) := fun u p q hp hq =>
    φ.rowLink_path u (hE.row_link_conn u p q hp hq)
  have key : ∀ x y, Relation.EqvGen R x y → φ.r x = φ.r y ∧
      ∀ p q, E.corner x p = true → E.corner y q = true →
        Relation.ReflTransGen (G.rowLinkAdj (φ.r x)) (φ.c p) (φ.c q) ∧
        Relation.ReflTransGen (G.rowLinkAdj (φ.r x)) (φ.c q) (φ.c p) := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨e, p1, p2, h1, h2, ec⟩ := hR x y h
      refine ⟨e, fun p q hp hq => ⟨?_, ?_⟩⟩
      · have a := same x p p1 hp h1
        have b := same y p2 q h2 hq
        rw [← e, ← ec] at b
        exact a.trans b
      · have a := same y q p2 hq h2
        have b := same x p1 p h1 hp
        rw [← e, ← ec] at a
        exact a.trans b
    | refl x => exact ⟨rfl, fun p q hp hq => ⟨same x p q hp hq, same x q p hq hp⟩⟩
    | symm x y _ ih =>
      obtain ⟨e, h⟩ := ih
      refine ⟨e.symm, fun p q hp hq => ?_⟩
      rw [← e]
      exact ⟨(h q p hq hp).2, (h q p hq hp).1⟩
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨e1, h1⟩ := ih1
      obtain ⟨e2, h2⟩ := ih2
      refine ⟨e1.trans e2, fun p q hp hq => ?_⟩
      obtain ⟨s, hs⟩ := CUT_exists_corner E hE y
      have a := h1 p s hp hs
      have b := h2 s q hs hq
      rw [← e1] at b
      exact ⟨a.1.trans b.1, b.2.trans a.2⟩
  intro u p q hp hq
  obtain ⟨u1, p0, h1, hu1, rfl⟩ := hcorner u p hp
  obtain ⟨u2, q0, h2, hu2, rfl⟩ := hcorner u q hq
  have h := ((key u1 u2 (hfib u1 u2 (hu1.trans hu2.symm))).2 p0 q0 h1 h2).1
  rwa [hu1] at h

/-- The quotient by a relation on the leaves (route step S5): "For each block identify its rows
and its columns. There is no distinctness constraint between blocks. Identifying two corners
preserves connected links since each pair of united links shares the opposite neighbor after the
identifications. This gives exactly the stated diagrams" (`paper/squares.tex`, line 44). For an
admissible decorated diagram and any relation `π` on its leaves, the restricted sum is the value
of an admissible diagram. -/
theorem LDiagram.quotient {d : ℕ} {ρ κ ι L : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
    (D : LDiagram d ρ κ ι L) (hD : D.Admissible) (π : L → L → Bool) :
    ∃ G : PackedGDiagram, G.Admissible ∧
      ∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n), G.eval M i j = D.restrictedSum π M i j := by
  classical
  let R : ρ → ρ → Prop := fun u v => ∃ l l', π l l' = true ∧ D.lr l = u ∧ D.lr l' = v
  let C : κ → κ → Prop := fun u v => ∃ l l', π l l' = true ∧ D.lc l = u ∧ D.lc l' = v
  let _ : Fintype (Quot R) := Fintype.ofFinite _
  let _ : Fintype (Quot C) := Fintype.ofFinite _
  let G : GDiagram (Quot R) (Quot C) ι :=
    { pr := Quot.mk R D.pr
      pc := Quot.mk C D.pc
      x := fun s => Quot.mk R (D.x s)
      y := fun s => Quot.mk R (D.y s)
      a := fun s => Quot.mk C (D.a s)
      b := fun s => Quot.mk C (D.b s)
      corner := fun u v =>
        decide (∃ u0 v0, D.corner u0 v0 = true ∧ Quot.mk R u0 = u ∧ Quot.mk C v0 = v) }
  have hcorner : ∀ u v, G.corner u v = true →
      ∃ u0 v0, D.corner u0 v0 = true ∧ Quot.mk R u0 = u ∧ Quot.mk C v0 = v :=
    fun _ _ h => of_decide_eq_true h
  let φ : DHom D.toGDiagram G :=
    { r := Quot.mk R
      c := Quot.mk C
      s := id
      hx := fun _ => rfl
      hy := fun _ => rfl
      ha := fun _ => rfl
      hb := fun _ => rfl
      corner := fun u v h => decide_eq_true ⟨u, v, h, rfl, rfl⟩ }
  have hG : G.Admissible := by
    refine ⟨φ.corner _ _ hD.1.pin_corner, fun s => ?_, ?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hD.1.sq_corners s
      exact ⟨φ.corner _ _ h1, φ.corner _ _ h2, φ.corner _ _ h3, φ.corner _ _ h4⟩
    · have surj : ∀ z : Quot R ⊕ Quot C, ∃ z0, Sum.map φ.r φ.c z0 = z := by
        rintro (u | v)
        · obtain ⟨u0, h⟩ := Quot.exists_rep u
          exact ⟨Sum.inl u0, congrArg Sum.inl h⟩
        · obtain ⟨v0, h⟩ := Quot.exists_rep v
          exact ⟨Sum.inr v0, congrArg Sum.inr h⟩
      intro p q
      obtain ⟨p0, rfl⟩ := surj p
      obtain ⟨q0, rfl⟩ := surj q
      exact φ.corner_path (hD.1.corner_conn p0 q0)
    · refine merge_link D.toGDiagram G φ hD.1 R ?_ (fun _ _ h => Quot.eqvGen_exact h) hcorner
      rintro u1 u2 ⟨l, l', hl, rfl, rfl⟩
      exact ⟨Quot.sound ⟨l, l', hl, rfl, rfl⟩, D.lc l, D.lc l', hD.2 l, hD.2 l',
        Quot.sound ⟨l, l', hl, rfl, rfl⟩⟩
    · intro v u w hu hw
      refine merge_link D.toGDiagram.transpose G.transpose φ.transpose
        (GDiagram.admissible_transpose _ hD.1) C ?_ (fun _ _ h => Quot.eqvGen_exact h) ?_
        v u w hu hw
      · rintro v1 v2 ⟨l, l', hl, rfl, rfl⟩
        exact ⟨Quot.sound ⟨l, l', hl, rfl, rfl⟩, D.lr l, D.lr l', hD.2 l, hD.2 l',
          Quot.sound ⟨l, l', hl, rfl, rfl⟩⟩
      · intro v u h
        obtain ⟨u0, v0, h0, hu, hv⟩ := hcorner u v h
        exact ⟨v0, u0, h0, hv, hu⟩
  refine ⟨⟨_, _, _, G⟩, hG, fun n M i j => ?_⟩
  unfold PackedGDiagram.eval GDiagram.eval LDiagram.restrictedSum
  congr 1
  let F := fun (σ : ρ → Fin n) (τ : κ → Fin n) =>
    if σ D.pr = i ∧ τ D.pc = j then
      ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0
  have e : ∀ (σ : ρ → Fin n) (τ : κ → Fin n),
      (if σ D.pr = i ∧ τ D.pc = j ∧
          ∀ l l', π l l' = true → cellKer (fun l₀ => (σ (D.lr l₀), τ (D.lc l₀))) l l' = true then
        ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0)
      = if ∀ a b, R a b → σ a = σ b then
          (if ∀ a b, C a b → τ a = τ b then F σ τ else 0) else 0 := by
    intro σ τ
    have h : (∀ l l', π l l' = true →
          cellKer (fun l₀ => (σ (D.lr l₀), τ (D.lc l₀))) l l' = true)
        ↔ (∀ a b, R a b → σ a = σ b) ∧ (∀ a b, C a b → τ a = τ b) := by
      simp only [cellKer, decide_eq_true_eq, Prod.mk.injEq]
      constructor
      · intro h
        constructor
        · rintro a b ⟨l, l', hl, rfl, rfl⟩
          exact (h l l' hl).1
        · rintro a b ⟨l, l', hl, rfl, rfl⟩
          exact (h l l' hl).2
      · intro h l l' hl
        exact ⟨h.1 _ _ ⟨l, l', hl, rfl, rfl⟩, h.2 _ _ ⟨l, l', hl, rfl, rfl⟩⟩
    simp only [h, F]
    by_cases hr : ∀ a b, R a b → σ a = σ b
    · by_cases hc : ∀ a b, C a b → τ a = τ b
      · rw [ite_eq_left hr, ite_eq_left hc]
        exact if_congr ⟨fun k => ⟨k.1, k.2.1⟩, fun k => ⟨k.1, k.2, hr, hc⟩⟩ rfl rfl
      · rw [ite_eq_left hr, ite_eq_right hc]
        exact ite_eq_right fun k => hc k.2.2.2
    · rw [ite_eq_right hr]
      exact ite_eq_right fun k => hr k.2.2.1
  rw [Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => e σ τ]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_quot R]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [sum_quot C]
  rfl

end
end HadamardRecovery
end
