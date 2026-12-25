module

public import Mathlib
public import HadamardRecovery.GDiagram
public import HadamardRecovery.FHelpers

/-! The counting lemma for reduced diagrams. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {ρ κ ι : Type*}

/-- A reduced admissible diagram with at least as many free rows as free columns has a
selection with gain at least 2e. -/
theorem GDiagram.exists_selection [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (hD : D.Admissible) (hred : ∀ u, u ≠ D.pr → 4 ≤ D.pdeg u)
    (hrc : Fintype.card {v : κ // v ≠ D.pc} ≤ Fintype.card {u : ρ // u ≠ D.pr}) :
    ∃ (ord : {u : ρ // u ≠ D.pr} ≃ Fin (Fintype.card {u : ρ // u ≠ D.pr}))
      (S : Selection D.pattern.odd ord),
      2 * ((Fintype.card {u : ρ // u ≠ D.pr} : ℤ) + Fintype.card {v : κ // v ≠ D.pc}
        - Fintype.card ι) ≤ S.U.card := by
  classical
  -- connected order on the free rows
  obtain ⟨ord, hord⟩ := F_exists_order {u : ρ // u ≠ D.pr}
    (fun u => (F_rowGraph D).dist D.pr u.1)
  have earlier : ∀ u : {u : ρ // u ≠ D.pr}, ∃ s w, (D.x s = u.1 ∨ D.y s = u.1) ∧
      (D.x s = w ∨ D.y s = w) ∧ (w = D.pr ∨ ∃ h : w ≠ D.pr, ord ⟨w, h⟩ < ord u) := by
    intro u
    obtain ⟨w, ⟨-, s, hs⟩, hlt⟩ := F_exists_closer D hD D.pr u.1 u.2
    refine ⟨s, w, ?_, ?_, ?_⟩
    · rcases hs with ⟨h, -⟩ | ⟨-, h⟩
      exacts [Or.inl h, Or.inr h]
    · rcases hs with ⟨-, h⟩ | ⟨h, -⟩
      exacts [Or.inr h, Or.inl h]
    · by_cases h : w = D.pr
      · exact Or.inl h
      · exact Or.inr ⟨h, hord ⟨w, h⟩ u hlt⟩
  -- the first row of each column
  have hne : ∀ _v : {v : κ // v ≠ D.pc}, Nonempty {u : ρ // u ≠ D.pr} := by
    intro v
    have : 0 < Fintype.card {v : κ // v ≠ D.pc} := Fintype.card_pos_iff.2 ⟨v⟩
    exact Fintype.card_pos_iff.1 (lt_of_lt_of_le this hrc)
  let R : {v : κ // v ≠ D.pc} → Finset {u : ρ // u ≠ D.pr} := fun v =>
    Finset.univ.filter (fun w => D.corner w.1 v.1 = true)
  let t : {v : κ // v ≠ D.pc} → {u : ρ // u ≠ D.pr} := fun v =>
    if h : ((R v).image ord).Nonempty then ord.symm (((R v).image ord).min' h)
    else Classical.choice (hne v)
  have tmin : ∀ v w, D.corner w.1 v.1 = true → ord (t v) ≤ ord w := by
    intro v w hw
    have hm : ord w ∈ (R v).image ord :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)
    have h : ((R v).image ord).Nonempty := ⟨_, hm⟩
    simp only [t, dite_eq_left h, Equiv.apply_symm_apply]
    exact Finset.min'_le _ _ hm
  -- the columns owned by the pin, and by each free row
  let Fp : Finset {v : κ // v ≠ D.pc} := Finset.univ.filter (fun v => D.corner D.pr v.1 = true)
  let G : {u : ρ // u ≠ D.pr} → Finset {v : κ // v ≠ D.pc} := fun u =>
    Finset.univ.filter (fun v => ¬D.corner D.pr v.1 = true ∧ t v = u)
  let V : {u : ρ // u ≠ D.pr} → Finset {v : κ // v ≠ D.pc} := fun u =>
    (G u).filter (fun v => D.odd u.1 v.1 = true)
  have pick : ∀ u, ∃ W, W ⊆ V u ∧ W.card = min 2 (V u).card := fun u =>
    Finset.exists_subset_card_eq (min_le_right _ _)
  choose W hWV hWc using pick
  have Wt : ∀ u v, v ∈ W u → ¬D.corner D.pr v.1 = true ∧ t v = u ∧ D.odd u.1 v.1 = true := by
    intro u v hv
    have h1 := Finset.mem_filter.1 (hWV u hv)
    have h2 := (Finset.mem_filter.1 h1.1).2
    exact ⟨h2.1, h2.2, h1.2⟩
  have Ucard : (Finset.univ.biUnion W).card = ∑ u, min 2 (V u).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ => hWc u
    · intro u _ u' _ huu
      refine Finset.disjoint_left.2 fun v hv hv' => huu ?_
      exact (Wt u v hv).2.1.symm.trans (Wt u' v hv').2.1
  let S : Selection D.pattern.odd ord :=
    { U := Finset.univ.biUnion W
      t := t
      t_odd := by
        intro a ha
        obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.1 ha
        obtain ⟨-, h2, h3⟩ := Wt u a hu
        rw [h2]; exact h3
      t_first := by
        intro a _ x hx
        exact tmin a x (F_corner_of_odd D hD x.1 a.1 hx)
      two := by
        intro x
        have hsub : (Finset.univ.biUnion W).filter (fun a => t a = x) ⊆ W x := by
          intro a ha
          obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
          obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.1 ha1
          have e : u = x := (Wt u a hu).2.1.symm.trans ha2
          exact e ▸ hu
        refine (Finset.card_le_card hsub).trans ?_
        rw [hWc x]
        exact min_le_left _ _ }
  refine ⟨ord, S, ?_⟩
  -- the columns are partitioned
  have partition : Fp.card + ∑ u, (G u).card = Fintype.card {v : κ // v ≠ D.pc} := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {v : κ // v ≠ D.pc}))
      (fun v => D.corner D.pr v.1 = true)
    have h2 := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun v : {v : κ // v ≠ D.pc} => ¬D.corner D.pr v.1 = true))
      (t := Finset.univ) (f := t) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.filter_filter] at h2
    rw [h2, Finset.card_univ] at h1
    exact h1
  have pinBound : Fp.card ≤ D.occ D.pr := by
    have hle : Fp.card ≤ ((F_nbrs D D.pr).erase D.pc).card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun v hv => ?_)
        Subtype.val_injective.injOn
      refine Finset.mem_erase.2 ⟨v.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      exact (Finset.mem_filter.1 hv).2
    have hpc : D.pc ∈ F_nbrs D D.pr :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hD.pin_corner⟩
    have h1 := Finset.card_erase_add_one hpc
    have h2 := (F_link_size D hD D.pr).1
    omega
  have rowBound : ∀ u, (G u).card + 3 ≤ D.occ u.1 + min 2 (V u).card := by
    intro u
    obtain ⟨s, w, hsu, hsw, hw⟩ := earlier u
    have hcor : ∀ r, (D.x s = r ∨ D.y s = r) →
        D.corner r (D.a s) = true ∧ D.corner r (D.b s) = true := by
      intro r hr
      obtain ⟨h1, h2, h3, h4⟩ := hD.sq_corners s
      rcases hr with rfl | rfl
      exacts [⟨h1, h2⟩, ⟨h3, h4⟩]
    have notin : ∀ c, D.corner w c = true → ∀ v ∈ G u, v.1 ≠ c := by
      intro c hc v hv e
      obtain ⟨hp, ht⟩ := (Finset.mem_filter.1 hv).2
      rw [← e] at hc
      rcases hw with rfl | ⟨h, hlt⟩
      · exact hp hc
      · have := tmin v ⟨w, h⟩ hc
        rw [ht] at this
        exact absurd hlt (not_lt.2 this)
    have inN : ∀ v ∈ G u, D.corner u.1 v.1 = true := by
      intro v hv
      obtain ⟨hp, ht⟩ := (Finset.mem_filter.1 hv).2
      have : (R v).Nonempty := by
        have path := hD.corner_conn (Sum.inr v.1) (Sum.inl D.pr)
        rcases path.cases_head with e | ⟨c, hc, -⟩
        · cases e
        · rcases c with c | c
          · have hc' : D.corner c v.1 = true := hc
            have hcp : c ≠ D.pr := fun e => hp (e ▸ hc')
            exact ⟨⟨c, hcp⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc'⟩⟩
          · exact hc.elim
      have h : ((R v).image ord).Nonempty := this.image _
      have hm := Finset.min'_mem _ h
      obtain ⟨z, hz, he⟩ := Finset.mem_image.1 hm
      have : t v = z := by
        simp only [t, dite_eq_left h, ← he, Equiv.symm_apply_apply]
      rw [← ht, this]
      exact (Finset.mem_filter.1 hz).2
    have imG : (G u).image Subtype.val ⊆ F_nbrs D u.1 \ {D.a s, D.b s} := by
      intro c hc
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
      refine Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, inN v hv⟩, ?_⟩
      rw [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨notin _ (hcor w hsw).1 v hv, notin _ (hcor w hsw).2 v hv⟩
    have hpair : {D.a s, D.b s} ⊆ F_nbrs D u.1 := by
      intro c hc
      rw [Finset.mem_insert, Finset.mem_singleton] at hc
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hc with rfl | rfl
      exacts [(hcor u.1 hsu).1, (hcor u.1 hsu).2]
    have Gcard : (G u).card + 1 ≤ D.occ u.1 := by
      have h1 := Finset.card_le_card imG
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at h1
      have h2 := Finset.card_sdiff_add_card_eq_card hpair
      have hL := F_link_size D hD u.1
      by_cases e : D.a s = D.b s
      · have h3 := hL.2 s hsu e
        have h4 : ({D.a s, D.b s} : Finset κ).card = 1 := by simp [e]
        omega
      · have h3 := hL.1
        have h4 : ({D.a s, D.b s} : Finset κ).card = 2 := Finset.card_pair e
        omega
    by_cases h2 : 2 ≤ (V u).card
    · omega
    have split : (V u).card + ((G u) \ (V u)).card = (G u).card := by
      have := Finset.card_sdiff_add_card_eq_card (s := V u) (t := G u)
        (Finset.filter_subset _ _)
      omega
    let O : Finset κ := Finset.univ.filter (fun c => D.odd u.1 c = true)
    have hO : O ⊆ F_nbrs D u.1 := by
      intro c hc
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        F_corner_of_odd D hD u.1 c (Finset.mem_filter.1 hc).2⟩
    have imD : ((G u) \ (V u)).image Subtype.val ⊆ F_nbrs D u.1 \ O := by
      intro c hc
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨hvG, hvV⟩ := Finset.mem_sdiff.1 hv
      refine Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, inN v hvG⟩, ?_⟩
      intro h
      exact hvV (Finset.mem_filter.2 ⟨hvG, (Finset.mem_filter.1 h).2⟩)
    have h3 := Finset.card_le_card imD
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at h3
    have h4 := Finset.card_sdiff_add_card_eq_card hO
    have h5 : 4 ≤ O.card := hred u.1 u.2
    have h6 := (F_link_size D hD u.1).1
    omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun u _ => rowBound u
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Ucard] at hsum
  have occ_total : D.occ D.pr + ∑ u : {u : ρ // u ≠ D.pr}, D.occ u.1 = 2 * Fintype.card ι := by
    rw [← F_sum_occ D, ← Finset.add_sum_erase Finset.univ (fun u => D.occ u) (Finset.mem_univ D.pr),
      Finset.sum_subtype (Finset.univ.erase D.pr) (p := fun u => u ≠ D.pr) (by simp)
        (fun u => D.occ u)]
  have hS : S.U = Finset.univ.biUnion W := rfl
  rw [hS]
  omega

end
end HadamardRecovery
end
