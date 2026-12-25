module

public import Mathlib
public import HadamardRecovery.GDiagram

/-! Helpers: row-graph connectivity, link sizes and a connected row order. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {ρ κ ι : Type*}

/-- L3: a used corner is a corner. -/
lemma F_corner_of_uses [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι) (hD : D.Admissible) (u : ρ) (v : κ)
    (h : 0 < D.uses u v) : D.corner u v = true := by
  unfold GDiagram.uses at h
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 h)
  obtain ⟨h1, h2, h3, h4⟩ := hD.sq_corners s
  by_contra hc
  apply hs
  have k1 : ¬(D.x s = u ∧ D.a s = v) := by
    rintro ⟨e, f⟩; rw [e, f] at h1; exact hc h1
  have k2 : ¬(D.x s = u ∧ D.b s = v) := by
    rintro ⟨e, f⟩; rw [e, f] at h2; exact hc h2
  have k3 : ¬(D.y s = u ∧ D.a s = v) := by
    rintro ⟨e, f⟩; rw [e, f] at h3; exact hc h3
  have k4 : ¬(D.y s = u ∧ D.b s = v) := by
    rintro ⟨e, f⟩; rw [e, f] at h4; exact hc h4
  simp only [k1, k2, k3, k4, ↓reduceIte, add_zero]

lemma F_corner_of_odd [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι) (hD : D.Admissible) (u : ρ) (v : κ)
    (h : D.odd u v = true) : D.corner u v = true := by
  refine F_corner_of_uses D hD u v ?_
  unfold GDiagram.odd at h
  have := of_decide_eq_true h
  omega

/-- The graph on rows: two distinct rows are adjacent when they share a square. -/
def F_rowGraph (D : GDiagram ρ κ ι) : SimpleGraph ρ where
  Adj u w := u ≠ w ∧ ∃ s, (D.x s = u ∧ D.y s = w) ∨ (D.x s = w ∧ D.y s = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hs => hs.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- L4: the row graph of an admissible diagram is connected. -/
lemma F_rowGraph_reachable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι) (hD : D.Admissible) (u0 u : ρ) :
    (F_rowGraph D).Reachable u0 u := by
  have key : ∀ p, Relation.ReflTransGen D.cornerAdj (Sum.inl u0) p →
      Sum.elim (fun u => (F_rowGraph D).Reachable u0 u)
        (fun v => ∃ u, D.corner u v = true ∧ (F_rowGraph D).Reachable u0 u) p := by
    intro p hp
    induction hp with
    | refl => exact SimpleGraph.Reachable.refl u0
    | @tail b c _ hbc ih =>
      rcases b with b | b <;> rcases c with c | c
      · exact hbc.elim
      · exact ⟨b, hbc, ih⟩
      · obtain ⟨w, hw, hr⟩ := ih
        have path := hD.col_link_conn b w c hw hbc
        change (F_rowGraph D).Reachable u0 c
        clear hbc
        induction path with
        | refl => exact hr
        | @tail q q' _ hq ih2 =>
          by_cases e : q = q'
          · exact e ▸ ih2
          · obtain ⟨s, -, hs⟩ := hq
            have hadj : (F_rowGraph D).Adj q q' := ⟨e, s, hs⟩
            exact ih2.trans hadj.reachable
      · exact hbc.elim
  exact key (Sum.inl u) (hD.corner_conn _ _)

/-- A row other than the pin shares a square with a row closer to the pin. -/
lemma F_exists_closer [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι) (hD : D.Admissible) (r u : ρ)
    (hu : u ≠ r) :
    ∃ w, (F_rowGraph D).Adj u w ∧ (F_rowGraph D).dist r w < (F_rowGraph D).dist r u := by
  obtain ⟨p, hp⟩ := (F_rowGraph_reachable D hD u r).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hu
  | @cons _ w _ h q =>
    refine ⟨w, h, ?_⟩
    have hle := SimpleGraph.dist_le q.reverse
    rw [SimpleGraph.Walk.length_reverse] at hle
    rw [SimpleGraph.Walk.length_cons] at hp
    rw [SimpleGraph.dist_comm (u := r) (v := u)]
    omega

theorem F_exists_merge_square [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (hD : D.Admissible) (x : ρ) (hx : D.pr ≠ x) :
    ∃ s0 y, y ≠ x ∧ ((D.x s0 = x ∧ D.y s0 = y) ∨ (D.x s0 = y ∧ D.y s0 = x)) := by
  obtain ⟨w, hw, -⟩ := F_exists_closer D hD D.pr x hx.symm
  obtain ⟨hne, s, hs⟩ := hw
  exact ⟨s, w, hne.symm, hs⟩

/-- An order of a finite type refining a natural number rank. -/
lemma F_exists_order (α : Type*) [Fintype α] (f : α → ℕ) :
    ∃ ord : α ≃ Fin (Fintype.card α), ∀ a b, f a < f b → ord a < ord b := by
  classical
  let g : α → ℕ ×ₗ Fin (Fintype.card α) := fun a => toLex (f a, Fintype.equivFin α a)
  have hg : Function.Injective g := fun a b h =>
    (Fintype.equivFin α).injective (congrArg (fun z => (ofLex z).2) h)
  let : LinearOrder α := LinearOrder.lift' g hg
  refine ⟨(monoEquivOfFin α rfl).symm.toEquiv, fun a b h => ?_⟩
  have hab : a < b := by
    change g a < g b
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  exact (monoEquivOfFin α rfl).symm.strictMono hab

/-- The corners of a row. -/
def F_nbrs [Fintype κ] (D : GDiagram ρ κ ι) (u : ρ) : Finset κ :=
  Finset.univ.filter (fun v => D.corner u v = true)

/-- L5: the link at a row is connected, so it has at most one more vertex than it has
non-loop edges. -/
lemma F_link_size [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι) (hD : D.Admissible) (u : ρ) :
    (F_nbrs D u).card ≤ D.occ u + 1 ∧
      (∀ s, (D.x s = u ∨ D.y s = u) → D.a s = D.b s → (F_nbrs D u).card ≤ D.occ u) := by
  classical
  let sq : ι ⊕ ι → ι := Sum.elim id id
  let T : Finset (ι ⊕ ι) := (Finset.univ.filter (fun s => D.x s = u)).disjSum
    (Finset.univ.filter (fun s => D.y s = u))
  have hT : T.card = D.occ u := by
    simp only [T, Finset.card_disjSum, Finset.card_filter]
    unfold GDiagram.occ
    rw [Finset.sum_add_distrib]
  let T' : Finset (ι ⊕ ι) := T.filter (fun o => D.a (sq o) ≠ D.b (sq o))
  have hmem : ∀ s, (D.x s = u ∨ D.y s = u) → ∃ o ∈ T, sq o = s := by
    intro s h
    rcases h with h | h
    · exact ⟨Sum.inl s, Finset.inl_mem_disjSum.2 (by simpa using h), rfl⟩
    · exact ⟨Sum.inr s, Finset.inr_mem_disjSum.2 (by simpa using h), rfl⟩
  have main : (F_nbrs D u).card ≤ T'.card + 1 := by
    rcases (F_nbrs D u).eq_empty_or_nonempty with h0 | ⟨p0, hp0⟩
    · simp [h0]
    let N := {v : κ // D.corner u v = true}
    have hp0' : D.corner u p0 = true := (Finset.mem_filter.1 hp0).2
    let G : SimpleGraph N :=
      { Adj := fun p q => p ≠ q ∧ D.rowLinkAdj u p.1 q.1
        symm := ⟨fun _ _ h => by
          obtain ⟨hne, s, hs, hc⟩ := h
          exact ⟨hne.symm, s, hs, hc.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have hcor : ∀ p q, D.rowLinkAdj u p q → D.corner u q = true := by
      intro p q h
      obtain ⟨s, hs, hc⟩ := h
      obtain ⟨h1, h2, h3, h4⟩ := hD.sq_corners s
      rcases hs with e | e <;> rcases hc with ⟨-, f⟩ | ⟨f, -⟩
      · rw [e, f] at h2; exact h2
      · rw [e, f] at h1; exact h1
      · rw [e, f] at h4; exact h4
      · rw [e, f] at h3; exact h3
    have reach : ∀ p q : N, G.Reachable p q := by
      intro p q
      have path := hD.row_link_conn u p.1 q.1 p.2 q.2
      have key : ∀ w, Relation.ReflTransGen (D.rowLinkAdj u) p.1 w →
          ∀ hw : D.corner u w = true, G.Reachable p ⟨w, hw⟩ := by
        intro w hw
        induction hw with
        | refl => intro _; exact SimpleGraph.Reachable.refl _
        | @tail b c hab hbc ih =>
          intro hc
          have hb : D.corner u b = true := by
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
    have hN : Nat.card N = (F_nbrs D u).card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype (F_nbrs D u) (by simp [F_nbrs])
    have wit : ∀ e : G.edgeSet,
        ∃ o ∈ T', s(D.a (sq o), D.b (sq o)) = Sym2.map Subtype.val e.1 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ p q =>
        obtain ⟨hne, s, hs, hc⟩ := (SimpleGraph.mem_edgeSet G).1 he
        obtain ⟨o, ho, rfl⟩ := hmem s hs
        have hpq : p.1 ≠ q.1 := fun h => hne (Subtype.ext h)
        refine ⟨o, Finset.mem_filter.2 ⟨ho, ?_⟩, ?_⟩
        · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hpq
          · rw [h1, h2]; exact hpq.symm
        · rw [Sym2.map_mk]
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2]; exact Sym2.eq_swap
    choose f hf using wit
    have hinj : Function.Injective (fun e : G.edgeSet => (⟨f e, (hf e).1⟩ : T')) := by
      intro e e' h
      have h' : f e = f e' := congrArg Subtype.val h
      apply Subtype.ext
      apply Sym2.map.injective Subtype.val_injective
      rw [← (hf e).2, ← (hf e').2, h']
    have hE : Nat.card G.edgeSet ≤ T'.card := by
      have := Nat.card_le_card_of_injective _ hinj
      rwa [Nat.card_eq_fintype_card (α := T'), Fintype.card_coe] at this
    omega
  constructor
  · have : T'.card ≤ T.card := Finset.card_filter_le _ _
    omega
  · intro s hs hab
    obtain ⟨o, ho, rfl⟩ := hmem s hs
    have : T'.card < T.card := by
      refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨o, ho, ?_⟩)
      simpa using hab
    omega

/-- Handshake: the row occurrence counts add to twice the number of squares. -/
lemma F_sum_occ [Fintype ρ] [DecidableEq ρ] [Fintype ι] (D : GDiagram ρ κ ι) :
    ∑ u, D.occ u = 2 * Fintype.card ι := by
  unfold GDiagram.occ
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

end
end HadamardRecovery
end
