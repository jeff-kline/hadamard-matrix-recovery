module

public import Mathlib
public import HadamardRecovery.SqDefs
public import HadamardRecovery.GDiagramBasic
public import HadamardRecovery.EHelpers

/-! Helpers: the two sides of a cut square, the four child diagrams and the
factorization of a pinned sum over them. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

set_option linter.unusedSectionVars false

variable {n : ℕ} {ρ κ ι : Type*}
  [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- `false` on the rows reachable from pr without `s0`, `true` on the others. -/
def CUT_side (D : GDiagram ρ κ ι) (s0 : ι) (u : ρ) : Bool :=
  @decide (¬ Relation.ReflTransGen (D.rowAdjExcept s0) D.pr u) (Classical.propDecidable _)

/-- The pinned row of a child on row side `α`. -/
def CUT_pin (D : GDiagram ρ κ ι) (x : ρ) (α : Bool) : ρ := cond α x D.pr

/-- Membership in the row set of the child `(α, β)`. -/
def CUT_mem (D : GDiagram ρ κ ι) (s0 : ι) (x : ρ) (α β : Bool) (u : ρ) : Prop :=
  u = CUT_pin D x α ∨ (u ≠ D.pr ∧ u ≠ x ∧ CUT_side D s0 u = α ∧
    ∀ v, D.corner u v = true → CUT_side D.transpose s0 v = β)

open Classical in
/-- Row set of the child `(α, β)`. -/
def CUT_R (D : GDiagram ρ κ ι) (s0 : ι) (x : ρ) (α β : Bool) : Finset ρ :=
  Finset.univ.filter (fun u => CUT_mem D s0 x α β u)

/-- Square set of the child `(α, β)`. -/
def CUT_S (D : GDiagram ρ κ ι) (s0 : ι) (α β : Bool) : Finset ι :=
  Finset.univ.filter (fun s => s ≠ s0 ∧ CUT_side D s0 (D.x s) = α ∧
    CUT_side D.transpose s0 (D.a s) = β)

lemma CUT_mem_R (D : GDiagram ρ κ ι) (s0 : ι) (x : ρ) (α β : Bool) (u : ρ) :
    u ∈ CUT_R D s0 x α β ↔ CUT_mem D s0 x α β u := by
  simp [CUT_R]

lemma CUT_mem_S (D : GDiagram ρ κ ι) (s0 : ι) (α β : Bool) (s : ι) :
    s ∈ CUT_S D s0 α β ↔ s ≠ s0 ∧ CUT_side D s0 (D.x s) = α ∧
      CUT_side D.transpose s0 (D.a s) = β := by
  simp [CUT_S]

/-- The hypotheses of the bridge cut. -/
structure CUT_Data (D : GDiagram ρ κ ι) (s0 : ι) (x : ρ) (y : κ) : Prop where
  hD : D.Admissible
  xs : D.x s0 = D.pr
  ys : D.y s0 = x
  as' : D.a s0 = D.pc
  bs : D.b s0 = y
  hx : x ≠ D.pr
  hy : y ≠ D.pc
  hbr : ¬ Relation.ReflTransGen (D.rowAdjExcept s0) D.pr x
  hbc : ¬ Relation.ReflTransGen (D.transpose.rowAdjExcept s0) D.pc y

lemma CUT_Data.t {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ} (h : CUT_Data D s0 x y) :
    CUT_Data D.transpose s0 y x :=
  ⟨GDiagram.admissible_transpose D h.hD, h.as', h.bs, h.xs, h.ys, h.hy, h.hx, h.hbc, h.hbr⟩

lemma CUT_side_pr (D : GDiagram ρ κ ι) (s0 : ι) : CUT_side D s0 D.pr = false := by
  simp [CUT_side, Relation.ReflTransGen.refl]

lemma CUT_Data.side_x {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ} (h : CUT_Data D s0 x y) :
    CUT_side D s0 x = true := by
  simp [CUT_side, h.hbr]

lemma CUT_Data.side_pin {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ}
    (h : CUT_Data D s0 x y) (α : Bool) : CUT_side D s0 (CUT_pin D x α) = α := by
  cases α
  · exact CUT_side_pr D s0
  · exact h.side_x

lemma CUT_Data.mem_side {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ}
    (h : CUT_Data D s0 x y) {α β : Bool} {u : ρ} (hu : CUT_mem D s0 x α β u) :
    CUT_side D s0 u = α := by
  rcases hu with rfl | ⟨_, _, h3, _⟩
  · exact h.side_pin α
  · exact h3

/-- The rows of a square other than `s0` are on one side. -/
lemma CUT_same (D : GDiagram ρ κ ι) (s0 s : ι) (hs : s ≠ s0) (u w : ρ)
    (hu : D.x s = u ∨ D.y s = u) (hw : D.x s = w ∨ D.y s = w) :
    CUT_side D s0 u = CUT_side D s0 w := by
  have key : ∀ u w : ρ, (D.x s = u ∨ D.y s = u) → (D.x s = w ∨ D.y s = w) →
      Relation.ReflTransGen (D.rowAdjExcept s0) D.pr u →
      Relation.ReflTransGen (D.rowAdjExcept s0) D.pr w := by
    intro u w hu hw h
    by_cases e : u = w
    · exact e ▸ h
    refine h.tail ⟨e, s, hs, ?_⟩
    rcases hu with h1 | h1 <;> rcases hw with h2 | h2
    · exact absurd (h1.symm.trans h2) e
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd (h1.symm.trans h2) e
  unfold CUT_side
  exact decide_eq_decide.2 (not_congr ⟨key u w hu hw, key w u hw hu⟩)

/-- A row other than pr and x has all its corners on one column side. -/
lemma CUT_Data.link_side {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ}
    (h : CUT_Data D s0 x y) {u : ρ} (hpr : u ≠ D.pr) (hx : u ≠ x) {v w : κ}
    (hv : D.corner u v = true) (hw : D.corner u w = true) :
    CUT_side D.transpose s0 v = CUT_side D.transpose s0 w := by
  have path := h.hD.row_link_conn u v w hv hw
  clear hv hw
  induction path with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨s, hsu, hab⟩ := hbc
    have hs : s ≠ s0 := by
      rintro rfl
      rcases hsu with e | e
      · exact hpr (e.symm.trans h.xs)
      · exact hx (e.symm.trans h.ys)
    refine ih.trans (CUT_same D.transpose s0 s hs b c ?_ ?_)
    · rcases hab with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2
      · exact Or.inl h1

lemma CUT_exists_corner (D : GDiagram ρ κ ι) (hD : D.Admissible) (u : ρ) :
    ∃ v, D.corner u v = true := by
  by_cases hu : u = D.pr
  · exact ⟨D.pc, hu ▸ hD.pin_corner⟩
  rcases (hD.corner_conn (Sum.inl u) (Sum.inl D.pr)).cases_head with h | ⟨c, hc, _⟩
  · exact absurd (Sum.inl.inj h) hu
  rcases c with c | v
  · exact hc.elim
  · exact ⟨v, hc⟩

/-- A row of a square in the rectangle `(α, β)` belongs to that child. -/
lemma CUT_Data.mem_of_row {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ}
    (h : CUT_Data D s0 x y) {α β : Bool} {s : ι} {u : ρ}
    (hc : D.corner u (D.a s) = true) (hα : CUT_side D s0 u = α)
    (hβ : CUT_side D.transpose s0 (D.a s) = β) : CUT_mem D s0 x α β u := by
  by_cases hpr : u = D.pr
  · have : α = false := by rw [← hα, hpr]; exact CUT_side_pr D s0
    subst this
    exact Or.inl hpr
  by_cases hx : u = x
  · have : α = true := by rw [← hα, hx]; exact h.side_x
    subst this
    exact Or.inl hx
  exact Or.inr ⟨hpr, hx, hα, fun v hv => (h.link_side hpr hx hv hc).trans hβ⟩

/-- The four vertices of a square in the rectangle `(α, β)`. -/
lemma CUT_Data.mem_square {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ}
    (h : CUT_Data D s0 x y) {α β : Bool} {s : ι} (hs : s ∈ CUT_S D s0 α β) :
    CUT_mem D s0 x α β (D.x s) ∧ CUT_mem D s0 x α β (D.y s) ∧
      CUT_mem D.transpose s0 y β α (D.a s) ∧ CUT_mem D.transpose s0 y β α (D.b s) := by
  obtain ⟨hne, hα, hβ⟩ := (CUT_mem_S D s0 α β s).1 hs
  obtain ⟨c1, c2, c3, _⟩ := h.hD.sq_corners s
  have hy : CUT_side D s0 (D.y s) = α :=
    (CUT_same D s0 s hne (D.y s) (D.x s) (Or.inr rfl) (Or.inl rfl)).trans hα
  have hb : CUT_side D.transpose s0 (D.b s) = β :=
    (CUT_same D.transpose s0 s hne (D.b s) (D.a s) (Or.inr rfl) (Or.inl rfl)).trans hβ
  refine ⟨h.mem_of_row c1 hα hβ, h.mem_of_row c3 hy hβ, ?_, ?_⟩
  · exact h.t.mem_of_row (s := s) c1 hβ hα
  · exact h.t.mem_of_row (s := s) c2 hb hα

/-- A corner leaving the child through its column starts at the pinned row. -/
lemma CUT_Data.cross {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ}
    (h : CUT_Data D s0 x y) {α β : Bool} {u : ρ} {v : κ} (hc : D.corner u v = true)
    (hu : CUT_mem D s0 x α β u) (hv : ¬ CUT_mem D.transpose s0 y β α v) :
    u = CUT_pin D x α := by
  rcases hu with hu | ⟨hpr, hx, hα, hall⟩
  · exact hu
  refine absurd ?_ hv
  have hβ := hall v hc
  by_cases e1 : v = D.pc
  · have : β = false := by rw [← hβ, e1]; exact CUT_side_pr D.transpose s0
    subst this
    exact Or.inl e1
  by_cases e2 : v = y
  · have : β = true := by rw [← hβ, e2]; exact h.t.side_x
    subst this
    exact Or.inl e2
  refine Or.inr ⟨e1, e2, hβ, fun w hw => ?_⟩
  exact (h.t.link_side (u := v) e1 e2 (v := w) (w := u) hw hc).trans hα

lemma CUT_Data.pin_corner {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ}
    (h : CUT_Data D s0 x y) (α β : Bool) :
    D.corner (CUT_pin D x α) (CUT_pin D.transpose y β) = true := by
  obtain ⟨c1, c2, c3, c4⟩ := h.hD.sq_corners s0
  rw [h.xs, h.as'] at c1
  rw [h.xs, h.bs] at c2
  rw [h.ys, h.as'] at c3
  rw [h.ys, h.bs] at c4
  cases α <;> cases β
  · exact c1
  · exact c2
  · exact c3
  · exact c4

/-- The row links of a child are connected. -/
lemma CUT_Data.row_link {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ}
    (h : CUT_Data D s0 x y) {α β : Bool} {R : Finset ρ} {C : Finset κ} {S : Finset ι}
    (E : GDiagram {u // u ∈ R} {v // v ∈ C} {s // s ∈ S})
    (hR : ∀ u, u ∈ R ↔ CUT_mem D s0 x α β u)
    (hC : ∀ v, v ∈ C ↔ CUT_mem D.transpose s0 y β α v)
    (hS : ∀ s, s ∈ S ↔ s ≠ s0 ∧ CUT_side D s0 (D.x s) = α ∧
      CUT_side D.transpose s0 (D.a s) = β)
    (hpc : E.pc.1 = CUT_pin D.transpose y β)
    (hx : ∀ s, (E.x s).1 = D.x s.1) (hy : ∀ s, (E.y s).1 = D.y s.1)
    (ha : ∀ s, (E.a s).1 = D.a s.1) (hb : ∀ s, (E.b s).1 = D.b s.1)
    (hcor : ∀ u v, E.corner u v = D.corner u.1 v.1)
    (u : {u // u ∈ R}) (p q : {v // v ∈ C}) (hp : E.corner u p = true)
    (hq : E.corner u q = true) : Relation.ReflTransGen (E.rowLinkAdj u) p q := by
  classical
  let φ : κ → {v // v ∈ C} := fun z => if hz : z ∈ C then ⟨z, hz⟩ else E.pc
  have hφ : ∀ z : {v // v ∈ C}, φ z.1 = z := fun z => dite_eq_left z.2
  have hCside : ∀ z, z ∈ C → CUT_side D.transpose s0 z = β := fun z hz =>
    h.t.mem_side ((hC z).1 hz)
  have hu : CUT_side D s0 u.1 = α := h.mem_side ((hR _).1 u.2)
  have hout : ∀ z, CUT_side D.transpose s0 z ≠ β → φ z = E.pc := fun z hz =>
    dite_eq_right (fun hm => hz (hCside z hm))
  have hpinc : ∀ γ, φ (CUT_pin D.transpose y γ) = E.pc := by
    intro γ
    by_cases hγ : γ = β
    · rw [hγ, ← hpc]
      exact hφ E.pc
    · exact hout _ (by rw [h.t.side_pin]; exact hγ)
  have h0 : φ (D.a s0) = φ (D.b s0) := by
    have ea : φ (D.a s0) = E.pc := by rw [h.as']; exact hpinc false
    have eb : φ (D.b s0) = E.pc := by rw [h.bs]; exact hpinc true
    rw [ea, eb]
  have step : ∀ a b, D.rowLinkAdj u.1 a b →
      Relation.ReflTransGen (E.rowLinkAdj u) (φ a) (φ b) := by
    rintro a b ⟨s, hsu, hab⟩
    by_cases hs : s = s0
    · have e : φ a = φ b := by
        subst hs
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact h0
        · rw [← h1, ← h2]; exact h0.symm
      rw [e]
    have hab' : CUT_side D.transpose s0 (D.a s) = CUT_side D.transpose s0 a ∧
        CUT_side D.transpose s0 a = CUT_side D.transpose s0 b := by
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨congrArg _ h1, CUT_same D.transpose s0 s hs a b (Or.inl h1) (Or.inr h2)⟩
      · exact ⟨CUT_same D.transpose s0 s hs (D.a s) a (Or.inl rfl) (Or.inr h2),
          CUT_same D.transpose s0 s hs a b (Or.inr h2) (Or.inl h1)⟩
    by_cases hβ : CUT_side D.transpose s0 a = β
    · have hxu : CUT_side D s0 (D.x s) = α :=
        (CUT_same D s0 s hs (D.x s) u.1 (Or.inl rfl) hsu).trans hu
      have hsS : s ∈ S := (hS s).2 ⟨hs, hxu, hab'.1.trans hβ⟩
      have hm := h.mem_square ((CUT_mem_S D s0 α β s).2 ((hS s).1 hsS))
      have haC : a ∈ C ∧ b ∈ C := by
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact ⟨(hC _).2 hm.2.2.1, (hC _).2 hm.2.2.2⟩
        · rw [← h1, ← h2]; exact ⟨(hC _).2 hm.2.2.2, (hC _).2 hm.2.2.1⟩
      have ea : φ a = ⟨a, haC.1⟩ := dite_eq_left haC.1
      have eb : φ b = ⟨b, haC.2⟩ := dite_eq_left haC.2
      rw [ea, eb]
      refine .single ⟨⟨s, hsS⟩, ?_, ?_⟩
      · exact hsu.imp (fun e => Subtype.ext ((hx _).trans e))
          (fun e => Subtype.ext ((hy _).trans e))
      · exact hab.imp
          (fun e => ⟨Subtype.ext ((ha _).trans e.1), Subtype.ext ((hb _).trans e.2)⟩)
          (fun e => ⟨Subtype.ext ((ha _).trans e.1), Subtype.ext ((hb _).trans e.2)⟩)
    · have e : φ a = φ b := by
        rw [hout a hβ, hout b (by rw [← hab'.2]; exact hβ)]
      rw [e]
  have := E_rtg_map φ step (h.hD.row_link_conn u.1 p.1 q.1 (by rw [← hcor]; exact hp)
    (by rw [← hcor]; exact hq))
  rwa [hφ, hφ] at this

/-- A sub-diagram on the rectangle `(α, β)` is admissible. -/
lemma CUT_Data.admissible {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ}
    (h : CUT_Data D s0 x y) {α β : Bool} {R : Finset ρ} {C : Finset κ} {S : Finset ι}
    (E : GDiagram {u // u ∈ R} {v // v ∈ C} {s // s ∈ S})
    (hR : ∀ u, u ∈ R ↔ CUT_mem D s0 x α β u)
    (hC : ∀ v, v ∈ C ↔ CUT_mem D.transpose s0 y β α v)
    (hS : ∀ s, s ∈ S ↔ s ≠ s0 ∧ CUT_side D s0 (D.x s) = α ∧
      CUT_side D.transpose s0 (D.a s) = β)
    (hpr : E.pr.1 = CUT_pin D x α) (hpc : E.pc.1 = CUT_pin D.transpose y β)
    (hx : ∀ s, (E.x s).1 = D.x s.1) (hy : ∀ s, (E.y s).1 = D.y s.1)
    (ha : ∀ s, (E.a s).1 = D.a s.1) (hb : ∀ s, (E.b s).1 = D.b s.1)
    (hcor : ∀ u v, E.corner u v = D.corner u.1 v.1) : E.Admissible := by
  classical
  have hpin : E.corner E.pr E.pc = true := by
    rw [hcor, hpr, hpc]
    exact h.pin_corner α β
  refine ⟨hpin, ?_, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨c1, c2, c3, c4⟩ := h.hD.sq_corners s.1
    simp only [hcor, hx, hy, ha, hb]
    exact ⟨c1, c2, c3, c4⟩
  · let φr : ρ → {u // u ∈ R} := fun z => if hz : z ∈ R then ⟨z, hz⟩ else E.pr
    let φc : κ → {v // v ∈ C} := fun z => if hz : z ∈ C then ⟨z, hz⟩ else E.pc
    have edge : ∀ u v, D.corner u v = true → E.corner (φr u) (φc v) = true := by
      intro u v huv
      by_cases hu : u ∈ R
      · have eu : φr u = ⟨u, hu⟩ := dite_eq_left hu
        by_cases hv : v ∈ C
        · have ev : φc v = ⟨v, hv⟩ := dite_eq_left hv
          rw [eu, ev, hcor]
          exact huv
        · have ev : φc v = E.pc := dite_eq_right hv
          have e : u = CUT_pin D x α :=
            h.cross huv ((hR _).1 hu) (fun hm => hv ((hC _).2 hm))
          have eu' : φr u = E.pr := eu.trans (Subtype.ext (e.trans hpr.symm))
          rw [eu', ev]
          exact hpin
      · have eu : φr u = E.pr := dite_eq_right hu
        by_cases hv : v ∈ C
        · have ev : φc v = ⟨v, hv⟩ := dite_eq_left hv
          have e : v = CUT_pin D.transpose y β :=
            h.t.cross (u := v) (v := u) huv ((hC _).1 hv) (fun hm => hu ((hR _).2 hm))
          have ev' : φc v = E.pc := ev.trans (Subtype.ext (e.trans hpc.symm))
          rw [eu, ev']
          exact hpin
        · have ev : φc v = E.pc := dite_eq_right hv
          rw [eu, ev]
          exact hpin
    have hf : ∀ p q, D.cornerAdj p q → E.cornerAdj (Sum.map φr φc p) (Sum.map φr φc q) := by
      intro p q hpq
      rcases p with u | v <;> rcases q with u' | v'
      · exact hpq.elim
      · exact edge u v' hpq
      · exact edge u' v hpq
      · exact hpq.elim
    have hg : ∀ p, Sum.map φr φc (Sum.map Subtype.val Subtype.val p) = p := by
      intro p
      rcases p with u | v
      · exact congrArg Sum.inl (dite_eq_left u.2)
      · exact congrArg Sum.inr (dite_eq_left v.2)
    intro p q
    have := E_rtg_map (Sum.map φr φc) (E_single (Sum.map φr φc) hf)
      (h.hD.corner_conn (Sum.map Subtype.val Subtype.val p) (Sum.map Subtype.val Subtype.val q))
    rwa [hg, hg] at this
  · intro u p q hp hq
    exact h.row_link E hR hC hS hpc hx hy ha hb hcor u p q hp hq
  · intro v u w hu hw
    have hS' : ∀ s, s ∈ S ↔ s ≠ s0 ∧ CUT_side D.transpose s0 (D.transpose.x s) = β ∧
        CUT_side D.transpose.transpose s0 (D.transpose.a s) = α := by
      intro s
      rw [hS]
      exact and_congr_right fun _ => and_comm
    exact h.t.row_link (α := β) (β := α) E.transpose hC hR hS' hpr ha hb hx hy
      (fun v u => hcor u v) v u w hu hw

/-- The child diagram on the rectangle `(α, β)`. -/
def CUT_child {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ} (h : CUT_Data D s0 x y)
    (α β : Bool) :
    GDiagram {u // u ∈ CUT_R D s0 x α β} {v // v ∈ CUT_R D.transpose s0 y β α}
      {s // s ∈ CUT_S D s0 α β} where
  pr := ⟨CUT_pin D x α, (CUT_mem_R ..).2 (Or.inl rfl)⟩
  pc := ⟨CUT_pin D.transpose y β, (CUT_mem_R ..).2 (Or.inl rfl)⟩
  x s := ⟨D.x s.1, (CUT_mem_R ..).2 (h.mem_square s.2).1⟩
  y s := ⟨D.y s.1, (CUT_mem_R ..).2 (h.mem_square s.2).2.1⟩
  a s := ⟨D.a s.1, (CUT_mem_R ..).2 (h.mem_square s.2).2.2.1⟩
  b s := ⟨D.b s.1, (CUT_mem_R ..).2 (h.mem_square s.2).2.2.2⟩
  corner u v := D.corner u.1 v.1

lemma CUT_child_admissible {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ}
    (h : CUT_Data D s0 x y) (α β : Bool) : (CUT_child h α β).Admissible :=
  h.admissible (α := α) (β := β) (CUT_child h α β) (CUT_mem_R D s0 x α β)
    (CUT_mem_R D.transpose s0 y β α) (CUT_mem_S D s0 α β) rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- The value of a diagram with the two pins as nested indicators. -/
lemma CUT_eval (E : GDiagram ρ κ ι) (M : SignHadamard n) (p q : Fin n) :
    E.eval M p q = (∑ σ : ρ → Fin n, if σ E.pr = p then
        (∑ τ : κ → Fin n, if τ E.pc = q then
          ∏ s, squareSign M (σ (E.x s)) (σ (E.y s)) (τ (E.a s)) (τ (E.b s)) else 0)
        else 0) / (n : ℝ) ^ Fintype.card ι := by
  unfold GDiagram.eval
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : σ E.pr = p <;> simp [hσ]

/-- A pinned sum factors over classes of free vertices: the vertex `p` carries `i`, the
vertex `q` is summed, and each factor sees one class together with one of the two. -/
lemma CUT_split {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (p q : V) (hqp : q ≠ p) (sel : K → Bool) (w : V → K) (R : K → Finset V)
    (pin : (k : K) → {u // u ∈ R k}) (hpin : ∀ k, (pin k).1 = cond (sel k) q p)
    (hR : ∀ k u, u ∈ R k ↔ u = cond (sel k) q p ∨ (u ≠ p ∧ u ≠ q ∧ w u = k))
    (i : Fin n) (c : Fin n → ℝ) (F : (k : K) → ({u // u ∈ R k} → Fin n) → ℝ)
    (G : (V → Fin n) → ℝ)
    (hG : ∀ σ : V → Fin n, σ p = i → G σ = c (σ q) * ∏ k, F k (fun u => σ u.1)) :
    (∑ σ : V → Fin n, if σ p = i then G σ else 0)
      = ∑ l, c l * ∏ k, ∑ τ : {u // u ∈ R k} → Fin n,
          if τ (pin k) = cond (sel k) l i then F k τ else 0 := by
  classical
  let W := {u : V // u ≠ p ∧ u ≠ q}
  let ext : Fin n → (W → Fin n) → V → Fin n := fun l r u =>
    if h1 : u = p then i else if h2 : u = q then l else r ⟨u, h1, h2⟩
  have extp : ∀ l r, ext l r p = i := fun l r => dite_eq_left rfl
  have extq : ∀ l r, ext l r q = l := fun l r => by simp [ext, hqp]
  have extW : ∀ l r (u : W), ext l r u.1 = r u := fun l r u => by simp [ext, u.2.1, u.2.2]
  have linv : ∀ σ : V → Fin n, σ p = i → ext (σ q) (fun u => σ u.1) = σ := by
    intro σ hσ
    funext u
    by_cases h1 : u = p
    · rw [h1]; exact (extp (σ q) (fun u : W => σ u.1)).trans hσ.symm
    by_cases h2 : u = q
    · rw [h2]; exact extq (σ q) (fun u : W => σ u.1)
    exact extW (σ q) (fun u : W => σ u.1) ⟨u, h1, h2⟩
  have step1 : (∑ σ : V → Fin n, if σ p = i then G σ else 0)
      = ∑ l, ∑ r : W → Fin n, G (ext l r) := by
    rw [← Finset.sum_filter,
      ← Fintype.sum_prod_type' (f := fun (l : Fin n) (r : W → Fin n) => G (ext l r))]
    refine Finset.sum_bij' (fun σ _ => (σ q, fun u : W => σ u.1)) (fun a _ => ext a.1 a.2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, extp _ _⟩
    · intro σ hσ
      exact linv σ (Finset.mem_filter.1 hσ).2
    · intro a _
      refine Prod.ext (extq _ _) ?_
      funext u
      exact extW _ _ u
    · intro σ hσ
      exact congrArg G (linv σ (Finset.mem_filter.1 hσ).2).symm
  let e : (W → Fin n) ≃ ((k : K) → ({u : W // w u.1 = k} → Fin n)) :=
    { toFun := fun r _ u => r u.1
      invFun := fun g u => g (w u.1) ⟨u, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun g => by
        funext k ⟨u, hu⟩
        subst hu
        rfl }
  have mem : ∀ k (u : {u // u ∈ R k}), u.1 ≠ cond (sel k) q p →
      u.1 ≠ p ∧ u.1 ≠ q ∧ w u.1 = k := fun k u hu => ((hR k u.1).1 u.2).resolve_left hu
  have mem' : ∀ k (u : {u : W // w u.1 = k}), u.1.1 ∈ R k := fun k u =>
    (hR k _).2 (Or.inr ⟨u.1.2.1, u.1.2.2, u.2⟩)
  have ne' : ∀ k (u : {u : W // w u.1 = k}), u.1.1 ≠ cond (sel k) q p := by
    intro k u
    cases sel k
    · exact u.1.2.1
    · exact u.1.2.2
  let cext : (k : K) → Fin n → ({u : W // w u.1 = k} → Fin n) → {u // u ∈ R k} → Fin n :=
    fun k v g u => if h : u.1 = cond (sel k) q p then v
      else g ⟨⟨u.1, (mem k u h).1, (mem k u h).2.1⟩, (mem k u h).2.2⟩
  have cpin : ∀ k v g, cext k v g (pin k) = v := fun k v g => dite_eq_left (hpin k)
  have cfree : ∀ k v g (u : {u : W // w u.1 = k}), cext k v g ⟨u.1.1, mem' k u⟩ = g u :=
    fun k v g u => dite_eq_right (ne' k u)
  have child : ∀ (k : K) (v : Fin n),
      (∑ τ : {u // u ∈ R k} → Fin n, if τ (pin k) = v then F k τ else 0)
        = ∑ g : {u : W // w u.1 = k} → Fin n, F k (cext k v g) := by
    intro k v
    have cinv : ∀ τ : {u // u ∈ R k} → Fin n, τ (pin k) = v →
        cext k v (fun u => τ ⟨u.1.1, mem' k u⟩) = τ := by
      intro τ hτ
      funext u
      by_cases h : u.1 = cond (sel k) q p
      · have e : u = pin k := Subtype.ext (h.trans (hpin k).symm)
        rw [e]; exact (cpin k v (fun u => τ ⟨u.1.1, mem' k u⟩)).trans hτ.symm
      · exact dite_eq_right h
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun τ _ => fun u => τ ⟨u.1.1, mem' k u⟩) (fun g _ => cext k v g)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
    · intro g _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, cpin _ _ _⟩
    · intro τ hτ
      exact cinv τ (Finset.mem_filter.1 hτ).2
    · intro g _
      funext u
      exact cfree _ _ _ u
    · intro τ hτ
      exact congrArg (F k) (cinv τ (Finset.mem_filter.1 hτ).2).symm
  have restr : ∀ l r k, (fun u : {u // u ∈ R k} => ext l r u.1)
      = cext k (cond (sel k) l i) (e r k) := by
    intro l r k
    funext u
    by_cases h : u.1 = cond (sel k) q p
    · have e1 : u = pin k := Subtype.ext (h.trans (hpin k).symm)
      rw [e1]
      refine Eq.trans ?_ (cpin _ _ _).symm
      rw [hpin]
      cases sel k
      · exact extp _ _
      · exact extq _ _
    · have e1 : cext k (cond (sel k) l i) (e r k) u
          = e r k ⟨⟨u.1, (mem k u h).1, (mem k u h).2.1⟩, (mem k u h).2.2⟩ := dite_eq_right h
      exact (extW l r ⟨u.1, (mem k u h).1, (mem k u h).2.1⟩).trans e1.symm
  rw [step1]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [child]
  rw [Fintype.prod_sum, ← Equiv.sum_comp e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hG _ (extp l r)]
  exact congrArg₂ (· * ·) (congrArg c (extq l r))
    (Finset.prod_congr rfl fun k _ => congrArg (F k) (restr l r k))

/-- The factorization of the value through the four children. -/
lemma CUT_identity {D : GDiagram ρ κ ι} {s0 : ι} {x : ρ} {y : κ} (h : CUT_Data D s0 x y)
    (M : SignHadamard n) (i j : Fin n) :
    D.eval M i j = (∑ m, ∑ l, squareSign M i l j m *
        ∏ k : Bool × Bool, (CUT_child h k.1 k.2).eval M (cond k.1 l i) (cond k.2 m j)) / n := by
  classical
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := i.isLt; omega)
  let E := fun k : Bool × Bool => CUT_child h k.1 k.2
  let P := fun (k : Bool × Bool) (σ : {u // u ∈ CUT_R D s0 x k.1 k.2} → Fin n)
      (τ : {v // v ∈ CUT_R D.transpose s0 y k.2 k.1} → Fin n) =>
    ∏ s, squareSign M (σ ((E k).x s)) (σ ((E k).y s)) (τ ((E k).a s)) (τ ((E k).b s))
  let N := fun (k : Bool × Bool) (p q : Fin n) =>
    ∑ σ : {u // u ∈ CUT_R D s0 x k.1 k.2} → Fin n, if σ (E k).pr = p then
      (∑ τ : {v // v ∈ CUT_R D.transpose s0 y k.2 k.1} → Fin n,
        if τ (E k).pc = q then P k σ τ else 0) else 0
  have hN : ∀ k p q, (E k).eval M p q = N k p q / (n : ℝ) ^ (CUT_S D s0 k.1 k.2).card := by
    intro k p q
    rw [CUT_eval, Fintype.card_coe]
  have hfib : ∀ k : Bool × Bool, (Finset.univ.erase s0).filter
      (fun s => (CUT_side D s0 (D.x s), CUT_side D.transpose s0 (D.a s)) = k)
      = CUT_S D s0 k.1 k.2 := by
    intro k
    ext s
    simp [CUT_S, Prod.ext_iff]
  have hcard : (∑ k : Bool × Bool, (CUT_S D s0 k.1 k.2).card) + 1 = Fintype.card ι := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.erase s0)
      (t := (Finset.univ : Finset (Bool × Bool)))
      (f := fun s => (CUT_side D s0 (D.x s), CUT_side D.transpose s0 (D.a s)))
      (fun _ _ => Finset.mem_univ _)
    simp only [hfib] at h1
    rw [← h1, Finset.card_erase_add_one (Finset.mem_univ s0), Finset.card_univ]
  have hprod : ∀ (σ : ρ → Fin n) (τ : κ → Fin n),
      ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s))
        = squareSign M (σ D.pr) (σ x) (τ D.pc) (τ y) *
            ∏ k, P k (fun u => σ u.1) (fun v => τ v.1) := by
    intro σ τ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0), h.xs, h.ys, h.as', h.bs,
      ← Finset.prod_fiberwise (Finset.univ.erase s0)
        (fun s => (CUT_side D s0 (D.x s), CUT_side D.transpose s0 (D.a s)))]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hfib k]
    exact (Finset.prod_coe_sort (CUT_S D s0 k.1 k.2)
      (fun s => squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)))).symm
  choose cv hcv using fun u => CUT_exists_corner D h.hD u
  choose cu hcu using fun v => CUT_exists_corner D.transpose h.t.hD v
  have hwr : ∀ (k : Bool × Bool) (u : ρ), u ∈ CUT_R D s0 x k.1 k.2 ↔
      u = cond k.1 x D.pr ∨ (u ≠ D.pr ∧ u ≠ x ∧
        (CUT_side D s0 u, CUT_side D.transpose s0 (cv u)) = k) := by
    intro k u
    rw [CUT_mem_R, Prod.ext_iff]
    refine or_congr Iff.rfl (and_congr_right fun hpr => and_congr_right fun hx =>
      and_congr_right fun _ => ?_)
    exact ⟨fun hall => hall _ (hcv u),
      fun e v hv => (h.link_side hpr hx hv (hcv u)).trans e⟩
  have hwc : ∀ (k : Bool × Bool) (v : κ), v ∈ CUT_R D.transpose s0 y k.2 k.1 ↔
      v = cond k.2 y D.pc ∨ (v ≠ D.pc ∧ v ≠ y ∧
        (CUT_side D.transpose.transpose s0 (cu v), CUT_side D.transpose s0 v) = k) := by
    intro k v
    rw [CUT_mem_R, Prod.ext_iff]
    refine or_congr Iff.rfl (and_congr_right fun hpc => and_congr_right fun hy => ?_)
    rw [and_comm]
    refine and_congr_left fun _ => ?_
    exact ⟨fun hall => hall _ (hcu v),
      fun e u hu => (h.t.link_side hpc hy hu (hcu v)).trans e⟩
  have hcol : ∀ σ : ρ → Fin n,
      (∑ τ : κ → Fin n, if τ D.pc = j then
          ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0)
        = ∑ m, squareSign M (σ D.pr) (σ x) j m * ∏ k, ∑ τ,
            if τ (E k).pc = cond k.2 m j then P k (fun u => σ u.1) τ else 0 := by
    intro σ
    refine CUT_split D.pc y h.hy Prod.snd
      (fun v => (CUT_side D.transpose.transpose s0 (cu v), CUT_side D.transpose s0 v))
      (fun k => CUT_R D.transpose s0 y k.2 k.1) (fun k => (E k).pc) (fun _ => rfl) hwc j
      (fun m => squareSign M (σ D.pr) (σ x) j m) (fun k τ => P k (fun u => σ u.1) τ)
      (fun τ => ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s))) ?_
    intro τ hτ
    rw [hprod σ τ, hτ]
  have hrow : ∀ m,
      (∑ σ : ρ → Fin n, if σ D.pr = i then
          squareSign M (σ D.pr) (σ x) j m * ∏ k, ∑ τ,
            if τ (E k).pc = cond k.2 m j then P k (fun u => σ u.1) τ else 0 else 0)
        = ∑ l, squareSign M i l j m * ∏ k, N k (cond k.1 l i) (cond k.2 m j) := by
    intro m
    refine CUT_split D.pr x h.hx Prod.fst
      (fun u => (CUT_side D s0 u, CUT_side D.transpose s0 (cv u)))
      (fun k => CUT_R D s0 x k.1 k.2) (fun k => (E k).pr) (fun _ => rfl) hwr i
      (fun l => squareSign M i l j m)
      (fun k σ => ∑ τ, if τ (E k).pc = cond k.2 m j then P k σ τ else 0)
      (fun σ => squareSign M (σ D.pr) (σ x) j m * ∏ k, ∑ τ,
        if τ (E k).pc = cond k.2 m j then P k (fun u => σ u.1) τ else 0) ?_
    intro σ hσ
    rw [hσ]
  have htot : (∑ σ : ρ → Fin n, if σ D.pr = i then
        (∑ τ : κ → Fin n, if τ D.pc = j then
          ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0)
        else 0)
      = ∑ m, ∑ l, squareSign M i l j m * ∏ k, N k (cond k.1 l i) (cond k.2 m j) := by
    simp only [← hrow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hcol σ]
    by_cases hσ : σ D.pr = i <;> simp [hσ]
  have hterm : ∀ l m, squareSign M i l j m * ∏ k, N k (cond k.1 l i) (cond k.2 m j)
      = (squareSign M i l j m * ∏ k, (E k).eval M (cond k.1 l i) (cond k.2 m j)) *
          (n : ℝ) ^ (∑ k : Bool × Bool, (CUT_S D s0 k.1 k.2).card) := by
    intro l m
    rw [mul_assoc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hN, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  rw [CUT_eval, htot, ← hcard, pow_succ']
  simp only [hterm, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (pow_ne_zero _ hn)

end
end HadamardRecovery
end
