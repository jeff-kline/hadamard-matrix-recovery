module

public import Mathlib
public import HadamardRecovery.SqDefs
public import HadamardRecovery.LocalChange
public import HadamardRecovery.GDiagramBasic
public import HadamardRecovery.FHelpers

/-! The balanced case analysis. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

set_option linter.unusedSectionVars false

variable {ρ κ ι : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

/-- Square `s` joins the pin row to the row `w`. -/
def BC_mix (D : GDiagram ρ κ ι) (s : ι) (w : ρ) : Prop :=
  (D.x s = D.pr ∧ D.y s = w) ∨ (D.x s = w ∧ D.y s = D.pr)

/-- Square `s` has columns `c` and `d`, in some order. -/
def BC_cols (D : GDiagram ρ κ ι) (s : ι) (c d : κ) : Prop :=
  (D.a s = c ∧ D.b s = d) ∨ (D.a s = d ∧ D.b s = c)

/-- The contribution of one square to `uses`. -/
def BC_c (D : GDiagram ρ κ ι) (u : ρ) (v : κ) (s : ι) : ℕ :=
  (if D.x s = u ∧ D.a s = v then 1 else 0) + (if D.x s = u ∧ D.b s = v then 1 else 0) +
  (if D.y s = u ∧ D.a s = v then 1 else 0) + (if D.y s = u ∧ D.b s = v then 1 else 0)

/-- Adjacency of rows away from the pin row. -/
def BC_R (D : GDiagram ρ κ ι) (p q : ρ) : Prop :=
  p ≠ D.pr ∧ q ≠ D.pr ∧ ∃ s, (D.x s = p ∧ D.y s = q) ∨ (D.x s = q ∧ D.y s = p)

/-- The component of the row `u` away from the pin row. -/
def BC_comp (D : GDiagram ρ κ ι) (u : ρ) : Finset ρ := by
  classical
  exact Finset.univ.filter (fun w => Relation.ReflTransGen (BC_R D) u w)

lemma BC_mem_comp (D : GDiagram ρ κ ι) (u w : ρ) :
    w ∈ BC_comp D u ↔ Relation.ReflTransGen (BC_R D) u w := by
  classical
  simp [BC_comp]

lemma BC_rtg_symm {α : Type*} {r : α → α → Prop} (h : ∀ a b, r a b → r b a) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction hab with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (h _ _ hbc) ih

lemma BC_cross {α : Type*} {r : α → α → Prop} (P : α → Prop) {p q : α}
    (h : Relation.ReflTransGen r p q) (hp : P p) (hq : ¬P q) :
    ∃ p' q', P p' ∧ ¬P q' ∧ r p' q' := by
  induction h with
  | refl => exact absurd hp hq
  | @tail b c _ hbc ih =>
    by_cases hb : P b
    · exact ⟨b, c, hb, hq, hbc⟩
    · exact ih hb

lemma BC_ne_pr (D : GDiagram ρ κ ι) (u w : ρ) (hu : u ≠ D.pr)
    (h : Relation.ReflTransGen (BC_R D) u w) : w ≠ D.pr := by
  induction h with
  | refl => exact hu
  | tail _ hbc _ => exact hbc.2.1

lemma BC_isComp (D : GDiagram ρ κ ι) (u : ρ) (hu : u ≠ D.pr) :
    D.IsRowComponent (BC_comp D u) := by
  refine ⟨⟨u, (BC_mem_comp D u u).2 .refl⟩, ?_, ?_, ?_⟩
  · intro h
    exact BC_ne_pr D u D.pr hu ((BC_mem_comp D u _).1 h) rfl
  · intro p w s hp hw h
    have hp' := (BC_mem_comp D u p).1 hp
    exact (BC_mem_comp D u w).2 (hp'.tail ⟨BC_ne_pr D u p hu hp', hw, s, h⟩)
  · intro p hp q hq
    have key : ∀ w, Relation.ReflTransGen (BC_R D) u w → Relation.ReflTransGen
        (fun p q => p ∈ BC_comp D u ∧ q ∈ BC_comp D u ∧
          ∃ s, (D.x s = p ∧ D.y s = q) ∨ (D.x s = q ∧ D.y s = p)) u w := by
      intro w hw
      induction hw with
      | refl => exact .refl
      | @tail b c hab hbc ih =>
        exact ih.tail ⟨(BC_mem_comp D u b).2 hab, (BC_mem_comp D u c).2 (hab.tail hbc), hbc.2.2⟩
    have hp' := key p ((BC_mem_comp D u p).1 hp)
    have hq' := key q ((BC_mem_comp D u q).1 hq)
    refine (BC_rtg_symm ?_ hp').trans hq'
    rintro a b ⟨ha, hb, s, h⟩
    exact ⟨hb, ha, s, h.symm⟩

/-- A free row reaches a square joining its component to the pin row. -/
lemma BC_escape (D : GDiagram ρ κ ι) (hD : D.Admissible) (u : ρ) (hu : u ≠ D.pr) :
    ∃ s w, Relation.ReflTransGen (BC_R D) u w ∧ BC_mix D s w ∧ w ≠ D.pr := by
  have key : ∀ (a b : ρ), (F_rowGraph D).Walk a b → b = D.pr → a ≠ D.pr →
      ∃ s w, Relation.ReflTransGen (BC_R D) a w ∧ BC_mix D s w ∧ w ≠ D.pr := by
    intro a b p
    induction p with
    | nil => intro hb ha; exact absurd hb ha
    | @cons a c b h q ih =>
      intro hb ha
      obtain ⟨-, s, hs⟩ := h
      by_cases hc : c = D.pr
      · refine ⟨s, a, .refl, ?_, ha⟩
        rw [hc] at hs
        exact hs.symm
      · obtain ⟨s', w, hr, hm, hw⟩ := ih hb hc
        exact ⟨s', w, .head ⟨ha, hc, s, hs⟩ hr, hm, hw⟩
  obtain ⟨p⟩ := F_rowGraph_reachable D hD u D.pr
  exact key u D.pr p rfl hu

/-- A path from a free row to the pin row avoiding `s0` uses a joining square other than `s0`. -/
lemma BC_escape_except (D : GDiagram ρ κ ι) (s0 : ι) (u : ρ) (hu : u ≠ D.pr)
    (h : Relation.ReflTransGen (D.rowAdjExcept s0) u D.pr) :
    ∃ s w, s ≠ s0 ∧ Relation.ReflTransGen (BC_R D) u w ∧ BC_mix D s w ∧ w ≠ D.pr := by
  have key : ∀ b, Relation.ReflTransGen (D.rowAdjExcept s0) u b →
      (b ≠ D.pr ∧ Relation.ReflTransGen (BC_R D) u b) ∨
      (∃ s w, s ≠ s0 ∧ Relation.ReflTransGen (BC_R D) u w ∧ BC_mix D s w ∧ w ≠ D.pr) := by
    intro b hb
    induction hb with
    | refl => exact Or.inl ⟨hu, .refl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hb, hr⟩ | h'
      · obtain ⟨-, s, hs0, hs⟩ := hbc
        by_cases hc : c = D.pr
        · refine Or.inr ⟨s, b, hs0, hr, ?_, hb⟩
          rw [hc] at hs
          exact hs.symm
        · exact Or.inl ⟨hc, hr.tail ⟨hb, hc, s, hs⟩⟩
      · exact Or.inr h'
  rcases key _ h with ⟨h', -⟩ | h'
  · exact absurd rfl h'
  · exact h'

lemma BC_adj_symm (D : GDiagram ρ κ ι) (s0 : ι) (u w : ρ) (h : D.rowAdjExcept s0 u w) :
    D.rowAdjExcept s0 w u := by
  obtain ⟨hne, s, hs0, hs⟩ := h
  exact ⟨hne.symm, s, hs0, hs.symm⟩

lemma BC_inc_of_mix (D : GDiagram ρ κ ι) (s : ι) (w : ρ) (h : BC_mix D s w) :
    D.x s = D.pr ∨ D.y s = D.pr :=
  h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)

lemma BC_not_both (D : GDiagram ρ κ ι) (s : ι) (w : ρ) (h : BC_mix D s w) (hw : w ≠ D.pr) :
    ¬(D.x s = D.pr ∧ D.y s = D.pr) := by
  rintro ⟨e, f⟩
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact hw (h.symm.trans f)
  · exact hw (h.symm.trans e)

lemma BC_mix_of_inc (D : GDiagram ρ κ ι) (s : ι) (h : D.x s = D.pr ∨ D.y s = D.pr)
    (hb : ¬(D.x s = D.pr ∧ D.y s = D.pr)) : ∃ w, w ≠ D.pr ∧ BC_mix D s w := by
  rcases h with h | h
  · exact ⟨D.y s, fun e => hb ⟨h, e⟩, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨D.x s, fun e => hb ⟨e, h⟩, Or.inr ⟨rfl, h⟩⟩

lemma BC_c_le (D : GDiagram ρ κ ι) (u : ρ) (v : κ) (s : ι) : BC_c D u v s ≤ D.uses u v :=
  Finset.single_le_sum (f := fun s => BC_c D u v s) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ s)

lemma BC_two (D : GDiagram ρ κ ι) (u : ρ) (v : κ) (s t : ι) (h : s ≠ t) :
    BC_c D u v s + BC_c D u v t ≤ D.uses u v := by
  rw [← Finset.sum_pair (f := fun s => BC_c D u v s) h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma BC_three (D : GDiagram ρ κ ι) (u : ρ) (v : κ) (s t r : ι) (hst : s ≠ t) (hsr : s ≠ r)
    (htr : t ≠ r) : BC_c D u v s + BC_c D u v t + BC_c D u v r ≤ D.uses u v := by
  have h : ∑ q ∈ ({s, t, r} : Finset ι), BC_c D u v q
      = BC_c D u v s + BC_c D u v t + BC_c D u v r := by
    rw [Finset.sum_insert (by simp [hst, hsr]), Finset.sum_pair htr, add_assoc]
  rw [← h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma BC_c_pos (D : GDiagram ρ κ ι) (s : ι) (v : κ) (hs : D.x s = D.pr ∨ D.y s = D.pr)
    (hv : D.a s = v ∨ D.b s = v) : 1 ≤ BC_c D D.pr v s := by
  unfold BC_c
  rcases hs with h | h <;> rcases hv with h' | h' <;> simp [h, h'] <;> omega

lemma BC_c_mix (D : GDiagram ρ κ ι) (s : ι) (w : ρ) (h : BC_mix D s w) (hw : w ≠ D.pr) (v : κ) :
    BC_c D D.pr v s = (if D.a s = v then 1 else 0) + (if D.b s = v then 1 else 0) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [BC_c, h1, h2, hw]
  · simp [BC_c, h1, h2, hw]

lemma BC_c_both (D : GDiagram ρ κ ι) (s : ι) (h1 : D.x s = D.pr) (h2 : D.y s = D.pr) (v : κ) :
    BC_c D D.pr v s
      = 2 * ((if D.a s = v then 1 else 0) + (if D.b s = v then 1 else 0)) := by
  simp only [BC_c, h1, h2, true_and]
  omega

lemma BC_count_cols (D : GDiagram ρ κ ι) (s : ι) (c d : κ) (h : BC_cols D s c d) (hcd : c ≠ d) :
    ((if D.a s = c then 1 else 0) + (if D.b s = c then 1 else 0) : ℕ) = 1 ∧
    ((if D.a s = d then 1 else 0) + (if D.b s = d then 1 else 0) : ℕ) = 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2, hcd, hcd.symm]
  · simp [h1, h2, hcd, hcd.symm]

lemma BC_mem_nbhd (D : GDiagram ρ κ ι) (hD : D.Admissible) (s : ι) (v : κ)
    (hs : D.x s = D.pr ∨ D.y s = D.pr) (hv : D.a s = v ∨ D.b s = v) : v ∈ D.nbhd D.pr := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ v, F_corner_of_uses D hD D.pr v ?_⟩
  exact Nat.lt_of_lt_of_le (BC_c_pos D s v hs hv) (BC_c_le D D.pr v s)

lemma BC_uses_pos (D : GDiagram ρ κ ι) (hD : D.Admissible) (h2 : 1 < (D.nbhd D.pr).card)
    (v : κ) (hv : v ∈ D.nbhd D.pr) : 1 ≤ D.uses D.pr v := by
  obtain ⟨v', hv', hne⟩ := Finset.exists_mem_ne h2 v
  have path := hD.row_link_conn D.pr v v' (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hv').2
  obtain ⟨p, q, hp, hq, s, hs, hc⟩ := BC_cross (fun z => z = v) path rfl hne
  have hv2 : D.a s = v ∨ D.b s = v := by
    rcases hc with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact Or.inl (h1.trans hp)
    · exact Or.inr (h1.trans hp)
  exact Nat.le_trans (BC_c_pos D s v hs hv2) (BC_c_le D D.pr v s)

/-- If the link has a third vertex, some square leaves the pair `pc`, `t`. -/
lemma BC_out (D : GDiagram ρ κ ι) (hD : D.Admissible) (t v : κ) (hv : v ∈ D.nbhd D.pr)
    (h1 : v ≠ D.pc) (h2 : v ≠ t) (hpc : D.pc ∈ D.nbhd D.pr) :
    ∃ s p q, (D.x s = D.pr ∨ D.y s = D.pr) ∧ (p = D.pc ∨ p = t) ∧ (D.a s = p ∨ D.b s = p) ∧
      q ≠ D.pc ∧ q ≠ t ∧ (D.a s = q ∨ D.b s = q) := by
  have path := hD.row_link_conn D.pr D.pc v (Finset.mem_filter.1 hpc).2 (Finset.mem_filter.1 hv).2
  have hnv : ¬(v = D.pc ∨ v = t) := fun h => h.elim h1 h2
  obtain ⟨p, q, hp, hq, s, hs, hc⟩ :=
    BC_cross (fun z => z = D.pc ∨ z = t) path (Or.inl rfl) hnv
  refine ⟨s, p, q, hs, hp, ?_, fun e => hq (Or.inl e), fun e => hq (Or.inr e), ?_⟩
  · rcases hc with ⟨e, -⟩ | ⟨-, e⟩
    · exact Or.inl e
    · exact Or.inr e
  · rcases hc with ⟨-, e⟩ | ⟨e, -⟩
    · exact Or.inr e
    · exact Or.inl e

lemma BC_ne_sq (D : GDiagram ρ κ ι) (s s' : ι) (c d q : κ) (h : BC_cols D s c d)
    (h1 : q ≠ c) (h2 : q ≠ d) (hq : D.a s' = q ∨ D.b s' = q) : s' ≠ s := by
  intro e
  rw [e] at hq
  rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hq with f | f
  · exact h1 (f.symm.trans e1)
  · exact h2 (f.symm.trans e2)
  · exact h2 (f.symm.trans e1)
  · exact h1 (f.symm.trans e2)

lemma BC_occ (D : GDiagram ρ κ ι) :
    D.occ D.pr = (Finset.univ.filter (fun s => D.x s = D.pr ∨ D.y s = D.pr)).card
      + (Finset.univ.filter (fun s => D.x s = D.pr ∧ D.y s = D.pr)).card := by
  unfold GDiagram.occ
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : D.x s = D.pr <;> by_cases h2 : D.y s = D.pr <;> simp [h1, h2]

lemma BC_deg_sum (D : GDiagram ρ κ ι) (hD : D.Admissible) :
    ∑ v ∈ D.nbhd D.pr, D.uses D.pr v = 2 * D.occ D.pr := by
  have hand : ∀ (P : Prop) [Decidable P] (q : κ),
      (∑ v, if P ∧ q = v then 1 else 0 : ℕ) = if P then 1 else 0 := by
    intro P _ q
    by_cases h : P <;> simp [h]
  have huses : ∑ v, D.uses D.pr v = 2 * D.occ D.pr := by
    unfold GDiagram.uses GDiagram.occ
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Finset.sum_add_distrib, hand]
    omega
  rw [← huses]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
  by_contra h
  exact hv (Finset.mem_filter.2
    ⟨Finset.mem_univ v, F_corner_of_uses D hD D.pr v (Nat.pos_of_ne_zero h)⟩)

lemma BC_pdeg (D : GDiagram ρ κ ι) (hD : D.Admissible) :
    D.pdeg D.pr = ((D.nbhd D.pr).filter (fun v => D.uses D.pr v % 2 = 1)).card := by
  unfold GDiagram.pdeg
  congr 1
  ext v
  constructor
  · intro h
    have ho : D.odd D.pr v = true := (Finset.mem_filter.1 h).2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_univ v, F_corner_of_odd D hD D.pr v ho⟩, ?_⟩
    exact of_decide_eq_true ho
  · intro h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ v, decide_eq_true (Finset.mem_filter.1 h).2⟩

/-- L5': the link at the pin row has at most one more vertex than distinct non-loop column
pairs. -/
lemma BC_link (D : GDiagram ρ κ ι) (hD : D.Admissible) (E : Finset (Sym2 κ))
    (hE : ∀ s, (D.x s = D.pr ∨ D.y s = D.pr) → D.a s ≠ D.b s → s(D.a s, D.b s) ∈ E) :
    (D.nbhd D.pr).card ≤ E.card + 1 := by
  classical
  rcases (D.nbhd D.pr).eq_empty_or_nonempty with h0 | ⟨p0, hp0⟩
  · simp [h0]
  let N := {v : κ // D.corner D.pr v = true}
  have hp0' : D.corner D.pr p0 = true := (Finset.mem_filter.1 hp0).2
  let G : SimpleGraph N :=
    { Adj := fun p q => p ≠ q ∧ D.rowLinkAdj D.pr p.1 q.1
      symm := ⟨fun _ _ h => by
        obtain ⟨hne, s, hs, hc⟩ := h
        exact ⟨hne.symm, s, hs, hc.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hcor : ∀ p q, D.rowLinkAdj D.pr p q → D.corner D.pr q = true := by
    intro p q h
    obtain ⟨s, hs, hc⟩ := h
    have hv : D.a s = q ∨ D.b s = q := by
      rcases hc with ⟨-, f⟩ | ⟨f, -⟩
      · exact Or.inr f
      · exact Or.inl f
    exact (Finset.mem_filter.1 (BC_mem_nbhd D hD s q hs hv)).2
  have reach : ∀ p q : N, G.Reachable p q := by
    intro p q
    have path := hD.row_link_conn D.pr p.1 q.1 p.2 q.2
    have key : ∀ w, Relation.ReflTransGen (D.rowLinkAdj D.pr) p.1 w →
        ∀ hw : D.corner D.pr w = true, G.Reachable p ⟨w, hw⟩ := by
      intro w hw
      induction hw with
      | refl => intro _; exact SimpleGraph.Reachable.refl _
      | @tail b c hab hbc ih =>
        intro hc
        have hb : D.corner D.pr b = true := by
          rcases hab.cases_tail with e | ⟨d, -, hd⟩
          · rw [e]; exact p.2
          · exact hcor d b hd
        by_cases e : b = c
        · subst e; exact ih hc
        · have hadj : G.Adj ⟨b, hb⟩ ⟨c, hc⟩ :=
            ⟨fun h => e (congrArg Subtype.val h), hbc⟩
          exact (ih hb).trans hadj.reachable
    exact key q.1 path q.2
  have : Nonempty N := ⟨⟨p0, hp0'⟩⟩
  have conn : G.Connected := ⟨reach⟩
  have hV := conn.card_vert_le_card_edgeSet_add_one
  have hN : Nat.card N = (D.nbhd D.pr).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype (D.nbhd D.pr) (by simp [GDiagram.nbhd])
  have wit : ∀ e : G.edgeSet, Sym2.map Subtype.val e.1 ∈ E := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ p q =>
      obtain ⟨hne, s, hs, hc⟩ := (SimpleGraph.mem_edgeSet G).1 he
      have hpq : p.1 ≠ q.1 := fun h => hne (Subtype.ext h)
      have hab : D.a s ≠ D.b s := by
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hpq
        · rw [h1, h2]; exact hpq.symm
      have heq : s(D.a s, D.b s) = s(p.1, q.1) := by
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact Sym2.eq_swap
      change Sym2.map Subtype.val s(p, q) ∈ E
      rw [Sym2.map_mk]
      rw [← heq]
      exact hE s hs hab
  have hinj : Function.Injective (fun e : G.edgeSet => (⟨_, wit e⟩ : E)) := by
    intro e e' h
    apply Subtype.ext
    apply Sym2.map.injective Subtype.val_injective
    exact congrArg Subtype.val h
  have hcard : Nat.card G.edgeSet ≤ E.card := by
    have := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_eq_fintype_card (α := E), Fintype.card_coe] at this
  omega

lemma BC_join_le (D : GDiagram ρ κ ι) (Γ : Finset ρ) (T : Finset κ)
    (h : ∀ v ∈ T, ∃ s u, u ∈ Γ ∧ BC_mix D s u ∧ (D.a s = v ∨ D.b s = v)) :
    T.card ≤ D.joinCols Γ := by
  unfold GDiagram.joinCols
  exact Finset.card_le_card (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ v, h v hv⟩)

lemma BC_join_one (D : GDiagram ρ κ ι) (Γ : Finset ρ) (s : ι) (u : ρ) (hu : u ∈ Γ)
    (hm : BC_mix D s u) : 1 ≤ D.joinCols Γ := by
  have h := BC_join_le D Γ {D.a s} (fun v hv =>
    ⟨s, u, hu, hm, Or.inl (Finset.mem_singleton.1 hv).symm⟩)
  simpa using h

lemma BC_join_pair (D : GDiagram ρ κ ι) (Γ : Finset ρ) (s : ι) (u : ρ) (hu : u ∈ Γ)
    (hm : BC_mix D s u) : ∀ v ∈ ({D.a s, D.b s} : Finset κ),
      ∃ s u, u ∈ Γ ∧ BC_mix D s u ∧ (D.a s = v ∨ D.b s = v) := by
  intro v hv
  rcases Finset.mem_insert.1 hv with h | h
  · exact ⟨s, u, hu, hm, Or.inl h.symm⟩
  · exact ⟨s, u, hu, hm, Or.inr (Finset.mem_singleton.1 h).symm⟩

lemma BC_join_two (D : GDiagram ρ κ ι) (Γ : Finset ρ) (s : ι) (u : ρ) (hu : u ∈ Γ)
    (hm : BC_mix D s u) (hab : D.a s ≠ D.b s) : 2 ≤ D.joinCols Γ := by
  have h := BC_join_le D Γ _ (BC_join_pair D Γ s u hu hm)
  rwa [Finset.card_pair hab] at h

lemma BC_join_three (D : GDiagram ρ κ ι) (Γ : Finset ρ) (s s' : ι) (u u' : ρ) (hu : u ∈ Γ)
    (hu' : u' ∈ Γ) (hm : BC_mix D s u) (hm' : BC_mix D s' u') (hab : D.a s ≠ D.b s)
    (hab' : D.a s' ≠ D.b s') (hne : s(D.a s, D.b s) ≠ s(D.a s', D.b s')) :
    3 ≤ D.joinCols Γ := by
  have h := BC_join_le D Γ ({D.a s, D.b s} ∪ {D.a s', D.b s'}) (fun v hv =>
    (Finset.mem_union.1 hv).elim (BC_join_pair D Γ s u hu hm v)
      (BC_join_pair D Γ s' u' hu' hm' v))
  by_contra hc
  have hle : ({D.a s, D.b s} ∪ {D.a s', D.b s'} : Finset κ).card ≤ 2 := by omega
  have e1 : ({D.a s, D.b s} : Finset κ) = {D.a s, D.b s} ∪ {D.a s', D.b s'} :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (by rw [Finset.card_pair hab]; exact hle)
  have e2 : ({D.a s', D.b s'} : Finset κ) = {D.a s, D.b s} ∪ {D.a s', D.b s'} :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (by rw [Finset.card_pair hab']; exact hle)
  have e : ({D.a s, D.b s} : Finset κ) = {D.a s', D.b s'} := e1.trans e2.symm
  have m1 : D.a s ∈ ({D.a s', D.b s'} : Finset κ) := e ▸ Finset.mem_insert_self _ _
  have m2 : D.b s ∈ ({D.a s', D.b s'} : Finset κ) :=
    e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [Finset.mem_insert, Finset.mem_singleton] at m1 m2
  apply hne
  rw [Sym2.eq_iff]
  rcases m1 with f1 | f1 <;> rcases m2 with f2 | f2
  · exact absurd (f1.trans f2.symm) hab
  · exact Or.inl ⟨f1, f2⟩
  · exact Or.inr ⟨f1, f2⟩
  · exact absurd (f1.trans f2.symm) hab

lemma BC_uses_reorient (D : GDiagram ρ κ ι) (s0 : ι) (r c : Bool) (u : ρ) (v : κ) :
    (D.reorient s0 r c).uses u v = D.uses u v := by
  unfold GDiagram.uses
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s = s0
  · cases r <;> cases c <;> simp [GDiagram.reorient, h] <;> omega
  · simp [GDiagram.reorient, h]

lemma BC_uses_transpose (D : GDiagram ρ κ ι) (u : ρ) (v : κ) :
    D.transpose.uses v u = D.uses u v := by
  unfold GDiagram.uses
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [GDiagram.transpose, and_comm]
  omega

lemma BC_reduced_reorient (D : GDiagram ρ κ ι) (s0 : ι) (r c : Bool) (h : D.Reduced) :
    (D.reorient s0 r c).Reduced := by
  constructor
  · intro u hu
    have h' := h.1 u hu
    simp only [GDiagram.pdeg, GDiagram.odd, BC_uses_reorient] at h' ⊢
    exact h'
  · intro v hv
    have h' := h.2 v hv
    simp only [GDiagram.pdeg, GDiagram.odd, BC_uses_transpose, BC_uses_reorient] at h' ⊢
    exact h'

lemma BC_orient (D : GDiagram ρ κ ι) (s0 : ι) (w : ρ) (c d : κ) (hm : BC_mix D s0 w)
    (hc : BC_cols D s0 c d) : ∃ r q : Bool,
      (D.reorient s0 r q).x s0 = D.pr ∧ (D.reorient s0 r q).y s0 = w ∧
      (D.reorient s0 r q).a s0 = c ∧ (D.reorient s0 r q).b s0 = d := by
  have hr : ∃ r : Bool, (D.reorient s0 r false).x s0 = D.pr ∧
      (D.reorient s0 r false).y s0 = w := by
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, by simp [GDiagram.reorient, h1], by simp [GDiagram.reorient, h2]⟩
    · exact ⟨true, by simp [GDiagram.reorient, h2], by simp [GDiagram.reorient, h1]⟩
  have hq : ∃ q : Bool, (D.reorient s0 false q).a s0 = c ∧ (D.reorient s0 false q).b s0 = d := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, by simp [GDiagram.reorient, h1], by simp [GDiagram.reorient, h2]⟩
    · exact ⟨true, by simp [GDiagram.reorient, h2], by simp [GDiagram.reorient, h1]⟩
  obtain ⟨r, h1, h2⟩ := hr
  obtain ⟨q, h3, h4⟩ := hq
  exact ⟨r, q, h1, h2, h3, h4⟩

/-- The local change on two joining squares, after orienting them. -/
lemma BC_lc (D : GDiagram ρ κ ι) (hD : D.Admissible) (hred : D.Reduced) (s1 s2 : ι)
    (hs : s1 ≠ s2) (w1 w2 : ρ) (hw1 : w1 ≠ D.pr) (hw2 : w2 ≠ D.pr) (m1 : BC_mix D s1 w1)
    (m2 : BC_mix D s2 w2) (a t b : κ) (c1 : BC_cols D s1 a t) (c2 : BC_cols D s2 t b)
    (htc : t ≠ D.pc) (hat : a ≠ t) (hbt : b ≠ t) (huses : D.uses D.pr t = 2) :
    ∃ D' : GDiagram ρ κ ι, D'.Admissible ∧ D'.Reduced ∧ D'.pr = D.pr ∧ D'.pc = D.pc ∧
      (∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n), D'.eval M i j = D.eval M i j) ∧
      D'.occ D.pr + 1 = D.occ D.pr ∧ (b ≠ D.pc → D'.occCol D.pc = D.occCol D.pc) ∧
      D'.x s1 = D.pr ∧ D'.y s1 = w1 ∧ D'.a s1 = a ∧ D'.b s1 = b ∧
      D'.x s2 = w1 ∧ D'.y s2 = w2 ∧
      (∀ s, s ≠ s1 → s ≠ s2 → D'.x s = D.x s ∧ D'.y s = D.y s) := by
  obtain ⟨r1, q1, x1, y1, a1, b1⟩ := BC_orient D s1 w1 a t m1 c1
  obtain ⟨D1, hD1⟩ : ∃ D1, D1 = D.reorient s1 r1 q1 := ⟨_, rfl⟩
  have e2x : D1.x s2 = D.x s2 := by simp [hD1, GDiagram.reorient, hs.symm]
  have e2y : D1.y s2 = D.y s2 := by simp [hD1, GDiagram.reorient, hs.symm]
  have e2a : D1.a s2 = D.a s2 := by simp [hD1, GDiagram.reorient, hs.symm]
  have e2b : D1.b s2 = D.b s2 := by simp [hD1, GDiagram.reorient, hs.symm]
  have epr : D1.pr = D.pr := by simp [hD1, GDiagram.reorient]
  have m2' : BC_mix D1 s2 w2 := by
    unfold BC_mix
    rw [e2x, e2y, epr]
    exact m2
  have c2' : BC_cols D1 s2 t b := by
    unfold BC_cols
    rw [e2a, e2b]
    exact c2
  obtain ⟨r2, q2, x2, y2, a2, b2⟩ := BC_orient D1 s2 w2 t b m2' c2'
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = D1.reorient s2 r2 q2 := ⟨_, rfl⟩
  have p2 : D2.pr = D.pr := by simp [hD2, hD1, GDiagram.reorient]
  have c2pc : D2.pc = D.pc := by simp [hD2, hD1, GDiagram.reorient]
  have f1x : D2.x s1 = D2.pr := by
    rw [p2, ← x1, hD2, hD1]; simp [GDiagram.reorient, hs]
  have f1y : D2.y s1 = w1 := by
    refine Eq.trans ?_ y1
    rw [hD2, hD1]; simp [GDiagram.reorient, hs]
  have f1a : D2.a s1 = a := by
    refine Eq.trans ?_ a1
    rw [hD2, hD1]; simp [GDiagram.reorient, hs]
  have f1b : D2.b s1 = t := by
    refine Eq.trans ?_ b1
    rw [hD2, hD1]; simp [GDiagram.reorient, hs]
  have f2x : D2.x s2 = D2.pr := by rw [p2, hD2, x2, epr]
  have f2y : D2.y s2 = w2 := by rw [hD2]; exact y2
  have f2a : D2.a s2 = t := by rw [hD2]; exact a2
  have f2b : D2.b s2 = b := by rw [hD2]; exact b2
  have hxp : w1 ≠ D2.pr := by rw [p2]; exact hw1
  have hyp : w2 ≠ D2.pr := by rw [p2]; exact hw2
  have htc' : t ≠ D2.pc := by rw [c2pc]; exact htc
  have huses' : D2.uses D2.pr t = 2 := by
    rw [p2, hD2, BC_uses_reorient, hD1, BC_uses_reorient]; exact huses
  have hD2a : D2.Admissible := by
    rw [hD2, GDiagram.admissible_reorient, hD1, GDiagram.admissible_reorient]; exact hD
  have hD2r : D2.Reduced := by
    rw [hD2, hD1]; exact BC_reduced_reorient _ _ _ _ (BC_reduced_reorient _ _ _ _ hred)
  refine ⟨D2.localChange s1 s2 w1 w2 a t b,
    D2.admissible_localChange s1 s2 w1 w2 a t b hs f1x f1y f1a f1b f2x f2y f2a f2b
      hxp hyp htc' hat hbt huses' hD2a,
    D2.reduced_localChange s1 s2 w1 w2 a t b hs f1x f1y f1a f1b f2x f2y f2a f2b
      hxp hyp htc' hat hbt huses' hD2r,
    p2, c2pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n M i j
    rw [D2.eval_localChange s1 s2 w1 w2 a t b hs f1x f1y f1a f1b f2x f2y f2a f2b
      hxp hyp htc' hat hbt huses' M i j, hD2, GDiagram.eval_reorient, hD1,
      GDiagram.eval_reorient]
  · have h := D2.occ_localChange s1 s2 w1 w2 a t b hs f1x f1y f1a f1b f2x f2y f2a f2b
      hxp hyp htc' hat hbt huses'
    rw [p2] at h
    rw [h, hD2, GDiagram.occ_reorient, hD1, GDiagram.occ_reorient]
  · intro hbc
    have hbc' : b ≠ D2.pc := by rw [c2pc]; exact hbc
    have h := D2.occCol_localChange s1 s2 w1 w2 a t b hs f1x f1y f1a f1b f2x f2y f2a f2b
      hxp hyp htc' hat hbt huses' hbc'
    rw [c2pc] at h
    rw [h, hD2, GDiagram.occCol_reorient, hD1, GDiagram.occCol_reorient]
  · simp [GDiagram.localChange, p2]
  · simp [GDiagram.localChange]
  · simp [GDiagram.localChange]
  · simp [GDiagram.localChange]
  · simp [GDiagram.localChange, hs.symm]
  · simp [GDiagram.localChange, hs.symm]
  · intro s h1 h2
    constructor
    · simp [GDiagram.localChange, h1, h2, hD2, hD1, GDiagram.reorient]
    · simp [GDiagram.localChange, h1, h2, hD2, hD1, GDiagram.reorient]

/-- The local change outcome from a degree two column `t` of the link. -/
lemma BC_step (D : GDiagram ρ κ ι) (hD : D.Admissible) (hred : D.Reduced) (s1 s2 : ι)
    (hs : s1 ≠ s2) (w1 w2 : ρ) (hw1 : w1 ≠ D.pr) (hw2 : w2 ≠ D.pr) (m1 : BC_mix D s1 w1)
    (m2 : BC_mix D s2 w2) (t b : κ) (c1 : BC_cols D s1 D.pc t) (c2 : BC_cols D s2 t b)
    (htc : t ≠ D.pc) (hbt : b ≠ t) (hbc : b ≠ D.pc) (huses : D.uses D.pr t = 2) :
    ∃ D' : GDiagram ρ κ ι, D'.Admissible ∧ D'.Reduced ∧ D'.pr = D.pr ∧ D'.pc = D.pc ∧
      (∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n), D'.eval M i j = D.eval M i j) ∧
      D'.occ D'.pr + D'.occCol D'.pc < D.occ D.pr + D.occCol D.pc := by
  obtain ⟨D', h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    BC_lc D hD hred s1 s2 hs w1 w2 hw1 hw2 m1 m2 D.pc t b c1 c2 htc (Ne.symm htc) hbt huses
  refine ⟨D', h1, h2, h3, h4, h5, ?_⟩
  have h8 := h7 hbc
  rw [h3, h4]
  omega

/-- The leaf outcome. -/
lemma BC_leaf (D D0 : GDiagram ρ κ ι) (hD : D.Admissible) (s1 : ι) (w : ρ) (hw : w ≠ D.pr)
    (h1x : D.x s1 = D.pr) (h1y : D.y s1 = w) (h1a : D.a s1 = D.pc) (h1b : D.b s1 = D.pc)
    (honly : ∀ s, s ≠ s1 → D.x s ≠ D.pr ∧ D.y s ≠ D.pr)
    (heval : ∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n), D.eval M i j = D0.eval M i j) :
    ∃ D₁ : GDiagram ρ κ ι, ∃ (s1 : ι) (x : ρ) (hx : x ≠ D₁.pr)
      (honly : ∀ s, s ≠ s1 → D₁.x s ≠ D₁.pr ∧ D₁.y s ≠ D₁.pr),
      D₁.Admissible ∧
      (∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n), D₁.eval M i j = D0.eval M i j) ∧
      (D₁.leafDelete s1 x hx honly).Admissible ∧
      ∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n),
        D0.eval M i j = (∑ x', (D₁.leafDelete s1 x hx honly).eval M x' j) / n := by
  refine ⟨D, s1, w, hw, honly, hD, heval,
    D.admissible_leafDelete s1 w hw honly h1x h1y h1a h1b hD, ?_⟩
  intro n M i j
  rw [← heval]
  exact D.eval_leafDelete s1 w hw honly h1x h1y h1a h1b M i j

/-- Joining squares lie in different row components, so all are row bridges. -/
lemma BC_bridge (D : GDiagram ρ κ ι)
    (hinc : ∀ s, (D.x s = D.pr ∨ D.y s = D.pr) →
      (∃ w, w ≠ D.pr ∧ BC_mix D s w) ∧ D.a s ≠ D.b s)
    (hQ : ¬∃ s s' w w', s ≠ s' ∧ BC_mix D s w ∧ BC_mix D s' w' ∧ w ≠ D.pr ∧ w' ≠ D.pr ∧
      Relation.ReflTransGen (BC_R D) w w') : D.RowBridgeAt := by
  intro s hs
  obtain ⟨⟨w, hw, hm⟩, hab⟩ := hinc s hs
  have hxy : D.x s ≠ D.y s := by
    intro e
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hw (h2.symm.trans (e.symm.trans h1))
    · exact hw (h1.symm.trans (e.trans h2))
  refine ⟨hxy, hab, fun path => ?_⟩
  have path' : Relation.ReflTransGen (D.rowAdjExcept s) w D.pr := by
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at path
      exact BC_rtg_symm (BC_adj_symm D s) path
    · rw [h1, h2] at path
      exact path
  obtain ⟨s', w', hne, hr, hm', hw'⟩ := BC_escape_except D s w hw path'
  exact hQ ⟨s, s', w, w', hne.symm, hm, hm', hw, hw', hr⟩

/-- A balanced reduced diagram passes the test, admits a local change or a leaf deletion,
or has only row bridges at pr. -/
theorem BC_balanced_cases {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (hD : D.Admissible) (hred : D.Reduced)
    (hr : 1 ≤ Fintype.card {u : ρ // u ≠ D.pr})
    (hrc : Fintype.card {v : κ // v ≠ D.pc} = Fintype.card {u : ρ // u ≠ D.pr}) :
    (∃ Γ, D.IsRowComponent Γ ∧ 5 ≤ D.testValue Γ) ∨
    (∃ D' : GDiagram ρ κ ι, D'.Admissible ∧ D'.Reduced ∧ D'.pr = D.pr ∧ D'.pc = D.pc ∧
      (∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n), D'.eval M i j = D.eval M i j) ∧
      D'.occ D'.pr + D'.occCol D'.pc < D.occ D.pr + D.occCol D.pc) ∨
    (∃ D₁ : GDiagram ρ κ ι, ∃ (s1 : ι) (x : ρ) (hx : x ≠ D₁.pr)
      (honly : ∀ s, s ≠ s1 → D₁.x s ≠ D₁.pr ∧ D₁.y s ≠ D₁.pr),
      D₁.Admissible ∧
      (∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n), D₁.eval M i j = D.eval M i j) ∧
      (D₁.leafDelete s1 x hx honly).Admissible ∧
      ∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n),
        D.eval M i j = (∑ x', (D₁.leafDelete s1 x hx honly).eval M x' j) / n) ∨
    D.RowBridgeAt := by
  classical
  have _ := hrc
  obtain ⟨I, hI⟩ : ∃ I : Finset ι,
      I = Finset.univ.filter (fun s => D.x s = D.pr ∨ D.y s = D.pr) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Finset ι,
      P = Finset.univ.filter (fun s => D.x s = D.pr ∧ D.y s = D.pr) := ⟨_, rfl⟩
  have memI : ∀ s, s ∈ I ↔ (D.x s = D.pr ∨ D.y s = D.pr) := fun s => by simp [hI]
  have memP : ∀ s, s ∈ P ↔ (D.x s = D.pr ∧ D.y s = D.pr) := fun s => by simp [hP]
  have hocc : D.occ D.pr = I.card + P.card := by rw [hI, hP]; exact BC_occ D
  have hPI : P ⊆ I := fun s hs => (memI s).2 (Or.inl ((memP s).1 hs).1)
  obtain ⟨⟨u0, hu0⟩⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card {u : ρ // u ≠ D.pr} by omega)
  obtain ⟨s0, w0, hr0, hm0, hw0⟩ := BC_escape D hD u0 hu0
  have hs0I : s0 ∈ I := (memI s0).2 (BC_inc_of_mix D s0 w0 hm0)
  have hs0P : s0 ∉ P := fun h => BC_not_both D s0 w0 hm0 hw0 ((memP s0).1 h)
  have hIpos : 0 < I.card := Finset.card_pos.2 ⟨s0, hs0I⟩
  have hpcN : D.pc ∈ D.nbhd D.pr := Finset.mem_filter.2 ⟨Finset.mem_univ _, hD.pin_corner⟩
  have hNpos : 0 < (D.nbhd D.pr).card := Finset.card_pos.2 ⟨_, hpcN⟩
  have hcomp : ∀ w, w ≠ D.pr → D.IsRowComponent (BC_comp D w) ∧ w ∈ BC_comp D w :=
    fun w hw => ⟨BC_isComp D w hw, (BC_mem_comp D w w).2 .refl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, ε = if D.odd D.pr D.pc then 1 else 0 := ⟨_, rfl⟩
  have hε01 : 0 ≤ ε ∧ ε ≤ 1 := by rw [hε]; split <;> omega
  have hεp : ε ≤ (D.pdeg D.pr : ℤ) := by
    rw [hε]
    split
    · rename_i h
      have : 0 < D.pdeg D.pr :=
        Finset.card_pos.2 ⟨D.pc, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
      omega
    · omega
  have hT : ∀ Γ, 5 ≤ 2 * ((D.occ D.pr : ℤ) + 1 - (D.nbhd D.pr).card) + D.joinCols Γ
      + min 2 ((D.pdeg D.pr : ℤ) - ε) → 5 ≤ D.testValue Γ := by
    intro Γ h
    rw [hε] at h
    exact h
  have heven : D.pdeg D.pr % 2 = 0 := Nat.even_iff.1 (D.pdeg_even D.pr)
  obtain ⟨E, hE⟩ : ∃ E : Finset (Sym2 κ),
      E = (I.filter (fun s => D.a s ≠ D.b s)).image (fun s => s(D.a s, D.b s)) := ⟨_, rfl⟩
  have hL : (D.nbhd D.pr).card ≤ E.card + 1 := by
    refine BC_link D hD E fun s hs hab => ?_
    rw [hE]
    exact Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨(memI s).2 hs, hab⟩, rfl⟩
  have hE1 : E.card ≤ (I.filter (fun s => D.a s ≠ D.b s)).card := by
    rw [hE]; exact Finset.card_image_le
  have hE2 : (I.filter (fun s => D.a s ≠ D.b s)).card ≤ I.card := Finset.card_filter_le _ _
  have hdeg := BC_deg_sum D hD
  have hpdeg := BC_pdeg D hD
  rcases Nat.lt_trichotomy (D.nbhd D.pr).card (D.occ D.pr) with hlt | heq | hgt
  · -- the link is small
    refine Or.inl ⟨_, (hcomp w0 hw0).1, hT _ ?_⟩
    have := BC_join_one D (BC_comp D w0) s0 w0 (hcomp w0 hw0).2 hm0
    omega
  · rcases Nat.eq_zero_or_pos (D.pdeg D.pr) with hp0 | hppos
    · -- even link with as many vertices as occurrences: a cycle
      have hev : ∀ v ∈ D.nbhd D.pr, D.uses D.pr v % 2 = 0 := by
        intro v hv
        rw [hpdeg, Finset.card_eq_zero] at hp0
        have hnot : v ∉ (D.nbhd D.pr).filter (fun v => D.uses D.pr v % 2 = 1) := by
          rw [hp0]; simp
        rw [Finset.mem_filter] at hnot
        have : ¬D.uses D.pr v % 2 = 1 := fun h => hnot ⟨hv, h⟩
        omega
      have htwo : ∀ v ∈ D.nbhd D.pr, D.uses D.pr v = 2 := by
        by_cases h1 : (D.nbhd D.pr).card = 1
        · obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h1
          intro v hv
          rw [hz, Finset.mem_singleton] at hv
          rw [hz, Finset.sum_singleton] at hdeg
          rw [hv]
          omega
        · have hle : ∀ v ∈ D.nbhd D.pr, 2 ≤ D.uses D.pr v := by
            intro v hv
            have := BC_uses_pos D hD (by omega) v hv
            have := hev v hv
            omega
          have hsum : ∑ _v ∈ D.nbhd D.pr, 2 = ∑ v ∈ D.nbhd D.pr, D.uses D.pr v := by
            rw [Finset.sum_const, smul_eq_mul, hdeg]
            omega
          intro v hv
          exact ((Finset.sum_eq_sum_iff_of_le hle).1 hsum v hv).symm
      rcases (show (D.nbhd D.pr).card = 1 ∨ (D.nbhd D.pr).card = 2 ∨ 3 ≤ (D.nbhd D.pr).card by
        omega) with h1 | h2 | h3
      · -- one loop: a leaf
        obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h1
        have hzpc : D.pc = z := by
          rw [hz, Finset.mem_singleton] at hpcN; exact hpcN
        have hcol : ∀ v, (D.a s0 = v ∨ D.b s0 = v) → v = D.pc := by
          intro v hv
          have := BC_mem_nbhd D hD s0 v ((memI s0).1 hs0I) hv
          rw [hz, Finset.mem_singleton] at this
          rw [this, hzpc]
        have hc : BC_cols D s0 D.pc D.pc :=
          Or.inl ⟨hcol _ (Or.inl rfl), hcol _ (Or.inr rfl)⟩
        obtain ⟨r, q, x1, y1, a1, b1⟩ := BC_orient D s0 w0 D.pc D.pc hm0 hc
        have hP0 : P = ∅ := by
          rw [← Finset.card_eq_zero]; omega
        have honly : ∀ s, s ≠ s0 → (D.reorient s0 r q).x s ≠ (D.reorient s0 r q).pr ∧
            (D.reorient s0 r q).y s ≠ (D.reorient s0 r q).pr := by
          intro s hs
          have hsI : s ∉ I := by
            intro h
            exact hs (Finset.card_le_one.1 (by omega) s h s0 hs0I)
          rw [memI] at hsI
          have ex : (D.reorient s0 r q).x s = D.x s := by simp [GDiagram.reorient, hs]
          have ey : (D.reorient s0 r q).y s = D.y s := by simp [GDiagram.reorient, hs]
          rw [ex, ey]
          exact ⟨fun h => hsI (Or.inl h), fun h => hsI (Or.inr h)⟩
        exact Or.inr (Or.inr (Or.inl (BC_leaf (D.reorient s0 r q) D
          ((D.admissible_reorient s0 r q).2 hD) s0 w0 hw0 x1 y1 a1 b1 honly
          (fun n M i j => D.eval_reorient s0 r q M i j))))
      · -- two parallel edges: local change, then a leaf
        have h1 : ((D.nbhd D.pr).erase D.pc).card = 1 := by
          rw [Finset.card_erase_of_mem hpcN]; omega
        obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h1
        have htmem : t ∈ (D.nbhd D.pr).erase D.pc := by rw [ht]; exact Finset.mem_singleton_self t
        obtain ⟨htc, htN⟩ := Finset.mem_erase.1 htmem
        have hIne1 : I.card ≠ 1 := by
          intro h
          have : P = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro s hs
            have e := Finset.card_le_one.1 (by omega) s (hPI hs) s0 hs0I
            exact hs0P (e ▸ hs)
          rw [this, Finset.card_empty] at hocc
          omega
        have hI2 : I.card = 2 := by omega
        have hP0 : P = ∅ := by
          rw [← Finset.card_eq_zero]; omega
        have h2' : (I.erase s0).card = 1 := by
          rw [Finset.card_erase_of_mem hs0I]; omega
        obtain ⟨s2, hs2⟩ := Finset.card_eq_one.1 h2'
        have hs2mem : s2 ∈ I.erase s0 := by rw [hs2]; exact Finset.mem_singleton_self s2
        obtain ⟨hs20, hs2I⟩ := Finset.mem_erase.1 hs2mem
        have hother : ∀ s, s ≠ s0 → s ≠ s2 → s ∉ I := by
          intro s h0 h2 h
          have : s ∈ I.erase s0 := Finset.mem_erase.2 ⟨h0, h⟩
          rw [hs2, Finset.mem_singleton] at this
          exact h2 this
        obtain ⟨w2, hw2, hm2⟩ := BC_mix_of_inc D s2 ((memI s2).1 hs2I)
          (fun h => by
            have := (memP s2).2 h
            rw [hP0] at this
            simp at this)
        have hcol : ∀ s ∈ I, ∀ v, (D.a s = v ∨ D.b s = v) → v = D.pc ∨ v = t := by
          intro s hs v hv
          have hvN := BC_mem_nbhd D hD s v ((memI s).1 hs) hv
          by_cases e : v = D.pc
          · exact Or.inl e
          · have : v ∈ (D.nbhd D.pr).erase D.pc := Finset.mem_erase.2 ⟨e, hvN⟩
            rw [ht, Finset.mem_singleton] at this
            exact Or.inr this
        have huse : BC_c D D.pr D.pc s0 + BC_c D D.pr D.pc s2 = D.uses D.pr D.pc := by
          rw [← Finset.sum_pair (f := fun s => BC_c D D.pr D.pc s) hs20.symm]
          refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
          have h := hother s hs.1 hs.2
          rw [memI, not_or] at h
          simp [BC_c, h.1, h.2]
        rw [htwo _ hpcN, BC_c_mix D s0 w0 hm0 hw0, BC_c_mix D s2 w2 hm2 hw2] at huse
        have hnl : ∃ s ∈ I, D.a s ≠ D.b s := by
          have : 0 < (I.filter (fun s => D.a s ≠ D.b s)).card := by omega
          obtain ⟨s, hs⟩ := Finset.card_pos.1 this
          exact ⟨s, Finset.mem_filter.1 hs⟩
        have hone : ∀ s ∈ I,
            ((if D.a s = D.pc then 1 else 0) + (if D.b s = D.pc then 1 else 0) : ℕ) = 1 →
            BC_cols D s D.pc t := by
          intro s hs h
          have ha := hcol s hs _ (Or.inl rfl)
          have hb := hcol s hs _ (Or.inr rfl)
          by_cases ea : D.a s = D.pc
          · by_cases eb : D.b s = D.pc
            · simp [ea, eb] at h
            · exact Or.inl ⟨ea, hb.resolve_left eb⟩
          · by_cases eb : D.b s = D.pc
            · exact Or.inr ⟨ha.resolve_left ea, eb⟩
            · simp [ea, eb] at h
        have hnlone : ∀ s ∈ I, D.a s ≠ D.b s →
            ((if D.a s = D.pc then 1 else 0) + (if D.b s = D.pc then 1 else 0) : ℕ) = 1 := by
          intro s hs hab
          have ha := hcol s hs _ (Or.inl rfl)
          have hb := hcol s hs _ (Or.inr rfl)
          rcases ha with ha | ha
          · have eb : D.b s ≠ D.pc := fun e => hab (ha.trans e.symm)
            simp [ha, eb]
          · rcases hb with hb | hb
            · have ea : D.a s ≠ D.pc := fun e => hab (e.trans hb.symm)
              simp [ea, hb]
            · exact absurd (ha.trans hb.symm) hab
        have both : BC_cols D s0 D.pc t ∧ BC_cols D s2 D.pc t := by
          obtain ⟨s, hs, hab⟩ := hnl
          have h1s := hnlone s hs hab
          by_cases e0 : s = s0
          · rw [e0] at h1s
            exact ⟨hone s0 hs0I h1s, hone s2 hs2I (by omega)⟩
          · by_cases e2 : s = s2
            · rw [e2] at h1s
              exact ⟨hone s0 hs0I (by omega), hone s2 hs2I h1s⟩
            · exact absurd hs (hother s e0 e2)
        have c2 : BC_cols D s2 t D.pc := Or.symm both.2
        obtain ⟨D', a1, -, a3, a4, a5, -, -, b1, b2, b3, b4, b5, b6, b7⟩ :=
          BC_lc D hD hred s0 s2 hs20.symm w0 w2 hw0 hw2 hm0 hm2 D.pc t D.pc both.1 c2
            htc (Ne.symm htc) (Ne.symm htc) (htwo t htN)
        have honly : ∀ s, s ≠ s0 → D'.x s ≠ D'.pr ∧ D'.y s ≠ D'.pr := by
          intro s hs
          rw [a3]
          by_cases e : s = s2
          · rw [e, b5, b6]; exact ⟨hw0, hw2⟩
          · have h := hother s hs e
            rw [memI, not_or] at h
            obtain ⟨ex, ey⟩ := b7 s hs e
            rw [ex, ey]; exact h
        exact Or.inr (Or.inr (Or.inl (BC_leaf D' D a1 s0 w0 (by rw [a3]; exact hw0)
          (by rw [a3]; exact b1) b2 (by rw [a4]; exact b3) (by rw [a4]; exact b4) honly a5)))
      · -- a cycle of length at least three: local change
        have hcard2 : 1 < (D.nbhd D.pr).card := by omega
        obtain ⟨v, hvN, hvne⟩ := Finset.exists_mem_ne hcard2 D.pc
        have path := hD.row_link_conn D.pr D.pc v (Finset.mem_filter.1 hpcN).2
          (Finset.mem_filter.1 hvN).2
        obtain ⟨p, t, hp, htc, s1, hs1, hc1⟩ := BC_cross (fun z => z = D.pc) path rfl hvne
        rw [hp] at hc1
        have c1 : BC_cols D s1 D.pc t := hc1
        have htN : t ∈ D.nbhd D.pr := by
          refine BC_mem_nbhd D hD s1 t hs1 ?_
          rcases c1 with ⟨-, h⟩ | ⟨h, -⟩
          · exact Or.inr h
          · exact Or.inl h
        have hthird : ∃ z ∈ D.nbhd D.pr, z ≠ D.pc ∧ z ≠ t := by
          have h1 : 0 < (((D.nbhd D.pr).erase D.pc).erase t).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨htc, htN⟩),
              Finset.card_erase_of_mem hpcN]
            omega
          obtain ⟨z, hz⟩ := Finset.card_pos.1 h1
          obtain ⟨hzt, hz'⟩ := Finset.mem_erase.1 hz
          obtain ⟨hzpc, hzN⟩ := Finset.mem_erase.1 hz'
          exact ⟨z, hzN, hzpc, hzt⟩
        obtain ⟨z, hzN, hzpc, hzt⟩ := hthird
        obtain ⟨s3, p3, q3, hs3, hp3, hp3s, hq1, hq2, hq3⟩ :=
          BC_out D hD t z hzN hzpc hzt hpcN
        have hp32 : D.uses D.pr p3 = 2 := by
          rcases hp3 with e | e
          · rw [e]; exact htwo _ hpcN
          · rw [e]; exact htwo _ htN
        have h31 : s3 ≠ s1 := BC_ne_sq D s1 s3 D.pc t q3 c1 hq1 hq2 hq3
        have h3pos := BC_c_pos D s3 p3 hs3 hp3s
        have hcount := BC_count_cols D s1 D.pc t c1 (Ne.symm htc)
        have h1p : ((if D.a s1 = p3 then 1 else 0) + (if D.b s1 = p3 then 1 else 0) : ℕ) = 1 := by
          rcases hp3 with e | e
          · rw [e]; exact hcount.1
          · rw [e]; exact hcount.2
        have hs1P : ¬(D.x s1 = D.pr ∧ D.y s1 = D.pr) := by
          rintro ⟨ex, ey⟩
          have h2 := BC_two D D.pr p3 s1 s3 h31.symm
          rw [BC_c_both D s1 ex ey, h1p, hp32] at h2
          omega
        obtain ⟨w1, hw1, hm1⟩ := BC_mix_of_inc D s1 hs1 hs1P
        have hc1t : BC_c D D.pr t s1 = 1 := by rw [BC_c_mix D s1 w1 hm1 hw1]; exact hcount.2
        have hex : ∃ s2, s2 ≠ s1 ∧ BC_c D D.pr t s2 ≠ 0 := by
          by_contra h
          have : D.uses D.pr t = BC_c D D.pr t s1 :=
            Finset.sum_eq_single (f := fun s => BC_c D D.pr t s) s1
              (fun s _ hs => by_contra fun hc => h ⟨s, hs, hc⟩)
              (fun h => absurd (Finset.mem_univ s1) h)
          rw [htwo t htN, hc1t] at this
          omega
        obtain ⟨s2, hs21, hc2⟩ := hex
        have h12 := BC_two D D.pr t s1 s2 hs21.symm
        rw [hc1t, htwo t htN] at h12
        have hs2 : D.x s2 = D.pr ∨ D.y s2 = D.pr := by
          by_contra h
          rw [not_or] at h
          exact hc2 (by simp [BC_c, h.1, h.2])
        have hs2P : ¬(D.x s2 = D.pr ∧ D.y s2 = D.pr) := by
          rintro ⟨ex, ey⟩
          have := BC_c_both D s2 ex ey t
          omega
        obtain ⟨w2, hw2, hm2⟩ := BC_mix_of_inc D s2 hs2 hs2P
        have hc2' := BC_c_mix D s2 w2 hm2 hw2 t
        have hex2 : ∃ b, BC_cols D s2 t b ∧ b ≠ t := by
          by_cases ea : D.a s2 = t
          · refine ⟨D.b s2, Or.inl ⟨ea, rfl⟩, fun eb => ?_⟩
            simp [ea, eb] at hc2'
            omega
          · by_cases eb : D.b s2 = t
            · exact ⟨D.a s2, Or.inr ⟨rfl, eb⟩, ea⟩
            · simp [ea, eb] at hc2'
              exact absurd hc2' hc2
        obtain ⟨b, c2, hbt⟩ := hex2
        have hbc : b ≠ D.pc := by
          intro e
          have c2' : BC_cols D s2 D.pc t := by
            rw [e] at c2; exact Or.symm c2
          have h32 : s3 ≠ s2 := BC_ne_sq D s2 s3 D.pc t q3 c2' hq1 hq2 hq3
          have hcount2 := BC_count_cols D s2 D.pc t c2' (Ne.symm htc)
          have h2p : ((if D.a s2 = p3 then 1 else 0) + (if D.b s2 = p3 then 1 else 0) : ℕ) = 1 := by
            rcases hp3 with e | e
            · rw [e]; exact hcount2.1
            · rw [e]; exact hcount2.2
          have h3 := BC_three D D.pr p3 s1 s2 s3 hs21.symm h31.symm h32.symm
          rw [BC_c_mix D s1 w1 hm1 hw1, BC_c_mix D s2 w2 hm2 hw2, h1p, h2p, hp32] at h3
          omega
        exact Or.inr (Or.inl (BC_step D hD hred s1 s2 hs21.symm w1 w2 hw1 hw2 hm1 hm2 t b
          c1 c2 htc hbt hbc (htwo t htN)))
    · -- odd link with as many vertices as occurrences
      have hp2 : 2 ≤ D.pdeg D.pr := by omega
      by_cases H : ∃ s w, BC_mix D s w ∧ w ≠ D.pr ∧ D.a s ≠ D.b s
      · obtain ⟨s, w, hm, hw, hab⟩ := H
        refine Or.inl ⟨_, (hcomp w hw).1, hT _ ?_⟩
        have := BC_join_two D (BC_comp D w) s w (hcomp w hw).2 hm hab
        omega
      · exfalso
        have hsub : I.filter (fun s => D.a s ≠ D.b s) ⊆ P := by
          intro s hs
          obtain ⟨hsI, hab⟩ := Finset.mem_filter.1 hs
          rw [memP]
          by_contra hc
          obtain ⟨w, hw, hm⟩ := BC_mix_of_inc D s ((memI s).1 hsI) hc
          exact H ⟨s, w, hm, hw, hab⟩
        have hle := Finset.card_le_card hsub
        have hI1 : I.card = 1 := by omega
        have hP0 : P = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro s hs
          have e := Finset.card_le_one.1 (by omega) s (hPI hs) s0 hs0I
          exact hs0P (e ▸ hs)
        rw [hP0, Finset.card_empty] at hocc
        have h1 : (D.nbhd D.pr).card = 1 := by omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h1
        have hzpc : D.pc = z := by
          rw [hz, Finset.mem_singleton] at hpcN; exact hpcN
        rw [hz, Finset.sum_singleton] at hdeg
        have huz : D.uses D.pr z = 2 := by omega
        rw [hpdeg, hz, Finset.filter_singleton] at hp2
        simp [huz] at hp2
  · -- the link is a tree
    have hP0 : P = ∅ := by
      rw [← Finset.card_eq_zero]; omega
    have hPc : P.card = 0 := by rw [hP0, Finset.card_empty]
    have hnl : I.filter (fun s => D.a s ≠ D.b s) = I :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hinj : Set.InjOn (fun s => s(D.a s, D.b s))
        (I.filter (fun s => D.a s ≠ D.b s) : Set ι) := by
      apply Finset.card_image_iff.1
      rw [← hE]
      omega
    have hN : (D.nbhd D.pr).card = D.occ D.pr + 1 := by omega
    have hinc : ∀ s, (D.x s = D.pr ∨ D.y s = D.pr) →
        (∃ w, w ≠ D.pr ∧ BC_mix D s w) ∧ D.a s ≠ D.b s := by
      intro s hs
      have hsI := (memI s).2 hs
      refine ⟨BC_mix_of_inc D s hs (fun h => ?_), ?_⟩
      · have := (memP s).2 h
        rw [hP0] at this
        simp at this
      · rw [← hnl] at hsI
        exact (Finset.mem_filter.1 hsI).2
    by_cases hQ : ∃ s s' w w', s ≠ s' ∧ BC_mix D s w ∧ BC_mix D s' w' ∧ w ≠ D.pr ∧
        w' ≠ D.pr ∧ Relation.ReflTransGen (BC_R D) w w'
    swap
    · exact Or.inr (Or.inr (Or.inr (BC_bridge D hinc hQ)))
    by_cases hw2 : 2 ≤ (D.pdeg D.pr : ℤ) - ε
    · obtain ⟨s, s', w, w', hne, hm, hm', hw, hw', hr'⟩ := hQ
      refine Or.inl ⟨_, (hcomp w hw).1, hT _ ?_⟩
      have hs := BC_inc_of_mix D s w hm
      have hs' := BC_inc_of_mix D s' w' hm'
      have hab := (hinc s hs).2
      have hab' := (hinc s' hs').2
      have hpair : s(D.a s, D.b s) ≠ s(D.a s', D.b s') := by
        intro e
        refine hne (hinj ?_ ?_ e)
        · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(memI s).2 hs, hab⟩)
        · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(memI s').2 hs', hab'⟩)
      have := BC_join_three D (BC_comp D w) s s' w w' (hcomp w hw).2
        ((BC_mem_comp D w w').2 hr') hm hm' hab hab' hpair
      omega
    · have h2 : 2 ≤ D.occ D.pr := by
        obtain ⟨s, s', w, w', hne, hm, hm', -⟩ := hQ
        have : 1 < I.card := Finset.one_lt_card.2
          ⟨s, (memI s).2 (BC_inc_of_mix D s w hm), s', (memI s').2 (BC_inc_of_mix D s' w' hm'), hne⟩
        omega
      have hcard2 : 1 < (D.nbhd D.pr).card := by omega
      have hpos := BC_uses_pos D hD hcard2
      -- the degrees are forced
      have hf : ∀ v ∈ D.nbhd D.pr,
          (if D.uses D.pr v % 2 = 1 then 1 else 2) ≤ D.uses D.pr v := by
        intro v hv
        have := hpos v hv
        split <;> omega
      have hfsum : ∑ v ∈ D.nbhd D.pr, (if D.uses D.pr v % 2 = 1 then 1 else 2)
          + D.pdeg D.pr = 2 * (D.nbhd D.pr).card := by
        rw [hpdeg, Finset.card_filter, ← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl (g := fun _ => 2) (fun v _ => by split <;> omega)]
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hle := Finset.sum_le_sum hf
      have hpne : D.pdeg D.pr ≠ 0 := by
        intro h0
        omega
      have hp2 : D.pdeg D.pr = 2 := by omega
      have hε1 : ε = 1 := by omega
      have hoddpc : D.uses D.pr D.pc % 2 = 1 := by
        rw [hε] at hε1
        split at hε1
        · rename_i h
          exact of_decide_eq_true h
        · omega
      have hsum : ∑ v ∈ D.nbhd D.pr, (if D.uses D.pr v % 2 = 1 then 1 else 2)
          = ∑ v ∈ D.nbhd D.pr, D.uses D.pr v := by omega
      have hdegf := (Finset.sum_eq_sum_iff_of_le hf).1 hsum
      have hupc : D.uses D.pr D.pc = 1 := by
        have h := hdegf D.pc hpcN
        simp only [hoddpc, ↓reduceIte] at h
        exact h.symm
      have hex1 : ∃ s1, BC_c D D.pr D.pc s1 ≠ 0 := by
        by_contra h
        have : D.uses D.pr D.pc = 0 :=
          Finset.sum_eq_zero (f := fun s => BC_c D D.pr D.pc s)
            (fun s _ => by_contra fun hc => h ⟨s, hc⟩)
        omega
      obtain ⟨s1, hc1⟩ := hex1
      have hs1 : D.x s1 = D.pr ∨ D.y s1 = D.pr := by
        by_contra h
        rw [not_or] at h
        exact hc1 (by simp [BC_c, h.1, h.2])
      obtain ⟨⟨w1, hw1, hm1⟩, hab1⟩ := hinc s1 hs1
      have hex1' : ∃ t, BC_cols D s1 D.pc t ∧ t ≠ D.pc := by
        by_cases ea : D.a s1 = D.pc
        · exact ⟨D.b s1, Or.inl ⟨ea, rfl⟩, fun eb => hab1 (ea.trans eb.symm)⟩
        · by_cases eb : D.b s1 = D.pc
          · exact ⟨D.a s1, Or.inr ⟨rfl, eb⟩, ea⟩
          · rw [BC_c_mix D s1 w1 hm1 hw1] at hc1
            simp [ea, eb] at hc1
      obtain ⟨t, c1, htc⟩ := hex1'
      have htN : t ∈ D.nbhd D.pr := by
        refine BC_mem_nbhd D hD s1 t hs1 ?_
        rcases c1 with ⟨-, h⟩ | ⟨h, -⟩
        · exact Or.inr h
        · exact Or.inl h
      have hcount := BC_count_cols D s1 D.pc t c1 (Ne.symm htc)
      have hut : D.uses D.pr t = 2 := by
        have h := hdegf t htN
        by_cases hodd : D.uses D.pr t % 2 = 1
        · exfalso
          simp only [hodd, ↓reduceIte] at h
          have h1 : 0 < (((D.nbhd D.pr).erase D.pc).erase t).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨htc, htN⟩),
              Finset.card_erase_of_mem hpcN]
            omega
          obtain ⟨z, hz⟩ := Finset.card_pos.1 h1
          obtain ⟨hzt, hz'⟩ := Finset.mem_erase.1 hz
          obtain ⟨hzpc, hzN⟩ := Finset.mem_erase.1 hz'
          obtain ⟨s3, p3, q3, hs3, hp3, hp3s, hq1, hq2, hq3⟩ :=
            BC_out D hD t z hzN hzpc hzt hpcN
          have hp31 : D.uses D.pr p3 = 1 := by
            rcases hp3 with e | e
            · rw [e]; exact hupc
            · rw [e]; exact h.symm
          have h31 : s3 ≠ s1 := BC_ne_sq D s1 s3 D.pc t q3 c1 hq1 hq2 hq3
          have h3pos := BC_c_pos D s3 p3 hs3 hp3s
          have h1p : ((if D.a s1 = p3 then 1 else 0) + (if D.b s1 = p3 then 1 else 0) : ℕ) = 1 := by
            rcases hp3 with e | e
            · rw [e]; exact hcount.1
            · rw [e]; exact hcount.2
          have h2 := BC_two D D.pr p3 s1 s3 h31.symm
          rw [BC_c_mix D s1 w1 hm1 hw1, h1p, hp31] at h2
          omega
        · simp only [hodd, ↓reduceIte] at h
          exact h.symm
      have hc1t : BC_c D D.pr t s1 = 1 := by rw [BC_c_mix D s1 w1 hm1 hw1]; exact hcount.2
      have hex : ∃ s2, s2 ≠ s1 ∧ BC_c D D.pr t s2 ≠ 0 := by
        by_contra h
        have : D.uses D.pr t = BC_c D D.pr t s1 :=
          Finset.sum_eq_single (f := fun s => BC_c D D.pr t s) s1
            (fun s _ hs => by_contra fun hc => h ⟨s, hs, hc⟩)
            (fun h => absurd (Finset.mem_univ s1) h)
        omega
      obtain ⟨s2, hs21, hc2⟩ := hex
      have hs2 : D.x s2 = D.pr ∨ D.y s2 = D.pr := by
        by_contra h
        rw [not_or] at h
        exact hc2 (by simp [BC_c, h.1, h.2])
      obtain ⟨⟨w2, hw2', hm2⟩, hab2⟩ := hinc s2 hs2
      have hex2 : ∃ b, BC_cols D s2 t b ∧ b ≠ t := by
        by_cases ea : D.a s2 = t
        · exact ⟨D.b s2, Or.inl ⟨ea, rfl⟩, fun eb => hab2 (ea.trans eb.symm)⟩
        · by_cases eb : D.b s2 = t
          · exact ⟨D.a s2, Or.inr ⟨rfl, eb⟩, ea⟩
          · rw [BC_c_mix D s2 w2 hm2 hw2'] at hc2
            simp [ea, eb] at hc2
      obtain ⟨b, c2, hbt⟩ := hex2
      have hbc : b ≠ D.pc := by
        intro e
        have c2' : BC_cols D s2 D.pc t := by
          rw [e] at c2; exact Or.symm c2
        have hcount2 := BC_count_cols D s2 D.pc t c2' (Ne.symm htc)
        have h2 := BC_two D D.pr D.pc s1 s2 hs21.symm
        rw [BC_c_mix D s1 w1 hm1 hw1, BC_c_mix D s2 w2 hm2 hw2', hcount.1, hcount2.1, hupc] at h2
        omega
      exact Or.inr (Or.inl (BC_step D hD hred s1 s2 hs21.symm w1 w2 hw1 hw2' hm1 hm2 t b
        c1 c2 htc hbt hbc hut))

end
end HadamardRecovery
end
