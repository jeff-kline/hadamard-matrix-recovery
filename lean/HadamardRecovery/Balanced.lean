module

public import Mathlib
public import HadamardRecovery.SqDefs
public import HadamardRecovery.LocalChange
public import HadamardRecovery.GDiagramBasic
public import HadamardRecovery.Counting
public import HadamardRecovery.SQHelpers
public import HadamardRecovery.BCHelpers

/-! Pins only, the unbalanced bound, the test bound and the balanced case analysis. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ}

/-- With only the pin vertices every square sign is 1. -/
theorem GDiagram.eval_pins_only {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (hr : ∀ u, u = D.pr) (hc : ∀ v, v = D.pc) (hn : 0 < n)
    (M : SignHadamard n) (i j : Fin n) :
    D.eval M i j = 1 / (n : ℝ) ^ Fintype.card ι := by
  have _ := hn
  have hprod : ∀ (σ : ρ → Fin n) (τ : κ → Fin n),
      ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) = 1 := by
    intro σ τ
    refine Finset.prod_eq_one fun s _ => ?_
    rw [hr (D.x s), hr (D.y s)]
    exact collapsed_square M _ _ _
  unfold GDiagram.eval
  congr 1
  simp only [hprod]
  rw [Finset.sum_eq_single (fun _ : ρ => i)]
  · rw [Finset.sum_eq_single (fun _ : κ => j)]
    · simp
    · intro τ _ hτ
      have h : τ D.pc ≠ j := fun e => hτ (funext fun v => (congrArg τ (hc v)).trans e)
      simp [h]
    · simp
  · intro σ _ hσ
    have h : σ D.pr ≠ i := fun e => hσ (funext fun u => (congrArg σ (hr u)).trans e)
    simp [h]
  · simp

/-- Squared bound when there are fewer free columns than free rows. -/
theorem GDiagram.sq_bound_unbalanced {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (hD : D.Admissible) (hred : D.Reduced)
    (hrc : Fintype.card {v : κ // v ≠ D.pc} < Fintype.card {u : ρ // u ≠ D.pr})
    (M : SignHadamard n) :
    ∑ i, ∑ j, (D.eval M i j) ^ 2 ≤ Real.sqrt n := by
  obtain ⟨ord, hord⟩ := F_exists_order
    (Option ({u : ρ // u ≠ D.pr} ⊕ {u : ρ // u ≠ D.pr}))
    (fun x => x.elim 0 (Sum.elim (fun u => (F_rowGraph D).dist D.pr u.1)
      (fun u => (F_rowGraph D).dist D.pr u.1)))
  obtain ⟨G, S, hG, hGmem, hGsum, hU⟩ := SQ_select D.pattern.double (SQ_K D)
    (SQ_odd_K D hD) (SQ_has_K D hD) ord
  have rank : ∀ (b : Bool) (u : {u : ρ // u ≠ D.pr}),
      (SQ_row b u).elim 0 (Sum.elim (fun u => (F_rowGraph D).dist D.pr u.1)
        (fun u => (F_rowGraph D).dist D.pr u.1)) = (F_rowGraph D).dist D.pr u.1 := by
    intro b u
    cases b <;> rfl
  have pos : ∀ u : {u : ρ // u ≠ D.pr}, 0 < (F_rowGraph D).dist D.pr u.1 := by
    intro u
    obtain ⟨_s, _w, -, -, -, h⟩ := SQ_closer D hD u.1 u.2
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have rootlt : ∀ (b : Bool) (u : {u : ρ // u ≠ D.pr}), ord none < ord (SQ_row b u) := by
    intro b u
    refine hord _ _ ?_
    rw [rank]
    exact pos u
  have loss : ∀ (b : Bool) (u : {u : ρ // u ≠ D.pr}), (G (SQ_row b u)).card + 3 ≤ D.occ u.1
      + min 2 ((G (SQ_row b u)).filter
          (fun v => D.pattern.double (SQ_row b u) v = true)).card := by
    intro b u
    refine SQ_loss_dist D hD b u (hred.1 u.1 u.2) ord _ (hG _) (rootlt b u) ?_
    intro w hw
    refine hord _ _ ?_
    rw [rank, rank]
    exact hw
  have rootfirst : ∀ y, ord none ≤ ord y := by
    intro y
    rcases y with _ | (u | u)
    · exact le_rfl
    · exact (rootlt true u).le
    · exact (rootlt false u).le
  -- the root
  have hpos : 0 < Fintype.card {u : ρ // u ≠ D.pr} := by omega
  obtain ⟨u0⟩ := Fintype.card_pos_iff.1 hpos
  have hocc : 1 ≤ D.occ D.pr := by
    obtain ⟨w, ⟨-, s, hs⟩, -⟩ := F_exists_closer D hD u0.1 D.pr u0.2.symm
    unfold GDiagram.occ
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    rcases hs with ⟨h, -⟩ | ⟨-, h⟩ <;> simp only [h, ↓reduceIte] <;> omega
  have gle : (G none).card ≤ (Finset.univ.filter (fun v => SQ_K D none v = true)).card :=
    Finset.card_le_card fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hG none v hv).1⟩
  have hroot : (G none).card + 1
      ≤ min 2 ((G none).filter (fun v => D.pattern.double none v = true)).card
        + 2 * D.occ D.pr := by
    have hrc' := SQ_root_card D hD
    have hL := (F_link_size D hD D.pr).1
    by_cases hw : ∃ a : {v : κ // v ≠ D.pc}, D.odd D.pr a.1 = true
    · obtain ⟨a, ha⟩ := hw
      have hc : D.corner D.pr a.1 = true := F_corner_of_odd D hD _ _ ha
      have mem1 : (some (Sum.inl a) : Option (_ ⊕ _))
          ∈ (G none).filter (fun v => D.pattern.double none v = true) :=
        Finset.mem_filter.2 ⟨hGmem none _ hc (fun y _ => rootfirst y), ha⟩
      have mem2 : (some (Sum.inr a) : Option (_ ⊕ _))
          ∈ (G none).filter (fun v => D.pattern.double none v = true) :=
        Finset.mem_filter.2 ⟨hGmem none _ hc (fun y _ => rootfirst y), ha⟩
      have two : 1 < ((G none).filter (fun v => D.pattern.double none v = true)).card :=
        Finset.one_lt_card.2 ⟨_, mem1, _, mem2, by simp⟩
      omega
    · have hodd : ∀ v, D.odd D.pr v = false := by
        have hempty : Finset.univ.filter
            (fun a : {v : κ // v ≠ D.pc} => D.odd D.pr a.1 = true) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun a _ h => hw ⟨a, h⟩
        have hp := SQ_pdeg_pin D
        rw [hempty, Finset.card_empty] at hp
        have hev := Nat.even_iff.1 (GDiagram.pdeg_even D D.pr)
        have hz : D.pdeg D.pr = 0 := by
          split_ifs at hp <;> omega
        intro v
        unfold GDiagram.pdeg at hz
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
        exact Bool.eq_false_iff.2 (hz (Finset.mem_univ v))
      have := SQ_even_link D hD D.pr hocc hodd
      omega
  refine SQ_finish D M ord S (fun x => (G x).card)
    (fun x => min 2 ((G x).filter (fun v => D.pattern.double x v = true)).card)
    hGsum hU (fun _ => 0) (fun u => loss true u) (fun u => loss false u) ?_
  rw [Finset.sum_const_zero]
  omega

/-- Squared bound from a row component passing the test. -/
theorem GDiagram.sq_bound_of_test {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (hD : D.Admissible) (hred : D.Reduced)
    (hrc : Fintype.card {v : κ // v ≠ D.pc} = Fintype.card {u : ρ // u ≠ D.pr})
    (Γ : Finset ρ) (hΓ : D.IsRowComponent Γ) (htest : 5 ≤ D.testValue Γ)
    (M : SignHadamard n) :
    ∑ i, ∑ j, (D.eval M i j) ^ 2 ≤ Real.sqrt n := by
  obtain ⟨u0, hu0⟩ := hΓ.nonempty
  have ne_pr : ∀ u ∈ Γ, u ≠ D.pr := fun u hu e => hΓ.avoid (e ▸ hu)
  let H : SimpleGraph ρ :=
    { Adj := fun p q => (F_rowGraph D).Adj p q ∧ p ∈ Γ ∧ q ∈ Γ
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have reach : ∀ u ∈ Γ, H.Reachable u0 u := by
    intro u hu
    have path := hΓ.conn u0 hu0 u hu
    clear hu
    induction path with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      by_cases e : b = c
      · exact e ▸ ih
      · obtain ⟨hb, hc, hs⟩ := hbc
        have hadj : H.Adj b c := ⟨⟨e, hs⟩, hb, hc⟩
        exact ih.trans hadj.reachable
  have closer : ∀ u ∈ Γ, u ≠ u0 → ∃ w, H.Adj u w ∧ H.dist u0 w < H.dist u0 u := by
    intro u hu hne
    obtain ⟨p, hp⟩ := (reach u hu).symm.exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ w _ h q =>
      refine ⟨w, h, ?_⟩
      have hle := SimpleGraph.dist_le q.reverse
      rw [SimpleGraph.Walk.length_reverse] at hle
      rw [SimpleGraph.Walk.length_cons] at hp
      rw [SimpleGraph.dist_comm (u := u0) (v := u)]
      omega
  obtain ⟨N, hN⟩ : ∃ N, ∀ u, H.dist u0 u < N :=
    ⟨Finset.univ.sup (fun u => H.dist u0 u) + 1,
      fun u => Nat.lt_succ_of_le (Finset.le_sup (f := fun u => H.dist u0 u) (Finset.mem_univ u))⟩
  obtain ⟨d, hd⟩ : ∃ d : ρ → ℕ, d = fun u => (F_rowGraph D).dist D.pr u := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Option ({u : ρ // u ≠ D.pr} ⊕ {u : ρ // u ≠ D.pr}) → ℕ,
      f = fun x => x.elim N (Sum.elim (fun u => if u.1 ∈ Γ then H.dist u0 u.1 else N + d u.1)
        (fun u => N + d u.1)) := ⟨_, rfl⟩
  obtain ⟨ord, hord⟩ := F_exists_order
    (Option ({u : ρ // u ≠ D.pr} ⊕ {u : ρ // u ≠ D.pr})) f
  obtain ⟨G, S, hG, hGmem, hGsum, hU⟩ := SQ_select D.pattern.double (SQ_K D)
    (SQ_odd_K D hD) (SQ_has_K D hD) ord
  have froot : f none = N := by rw [hf]; rfl
  have fin1 : ∀ u : {u : ρ // u ≠ D.pr}, u.1 ∈ Γ → f (SQ_row true u) = H.dist u0 u.1 := by
    intro u hu
    rw [hf]
    change (if u.1 ∈ Γ then H.dist u0 u.1 else N + d u.1) = _
    simp only [hu, ↓reduceIte]
  have fout : ∀ (b : Bool) (u : {u : ρ // u ≠ D.pr}), ¬(b = true ∧ u.1 ∈ Γ) →
      f (SQ_row b u) = N + d u.1 := by
    intro b u h
    rw [hf]
    cases b
    · rfl
    · have hu : u.1 ∉ Γ := fun hu => h ⟨rfl, hu⟩
      change (if u.1 ∈ Γ then H.dist u0 u.1 else N + d u.1) = _
      simp only [hu, ↓reduceIte]
  have fle : ∀ (b : Bool) (u : {u : ρ // u ≠ D.pr}), f (SQ_row b u) ≤ N + d u.1 := by
    intro b u
    by_cases h : b = true ∧ u.1 ∈ Γ
    · obtain ⟨rfl, hu⟩ := h
      rw [fin1 u hu]
      have := hN u.1
      omega
    · exact (fout b u h).le
  have pos : ∀ u : {u : ρ // u ≠ D.pr}, 0 < d u.1 := by
    intro u
    obtain ⟨_s, _w, -, -, -, h⟩ := SQ_closer D hD u.1 u.2
    rw [hd]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) h
  -- the rows outside the first block
  have lossOut : ∀ (b : Bool) (u : {u : ρ // u ≠ D.pr}), ¬(b = true ∧ u.1 ∈ Γ) →
      (G (SQ_row b u)).card + 3 ≤ D.occ u.1
        + min 2 ((G (SQ_row b u)).filter
            (fun v => D.pattern.double (SQ_row b u) v = true)).card := by
    intro b u h
    refine SQ_loss_dist D hD b u (hred.1 u.1 u.2) ord _ (hG _) (hord _ _ ?_) ?_
    · rw [froot, fout b u h]
      have := pos u
      omega
    · intro w hw
      refine hord _ _ ?_
      rw [fout b u h]
      refine Nat.lt_of_le_of_lt (fle b w) ?_
      rw [hd]
      exact Nat.add_lt_add_left hw N
  -- the first block
  have lossΓ : ∀ u : {u : ρ // u ≠ D.pr}, u.1 ∈ Γ → u.1 ≠ u0 →
      (G (SQ_row true u)).card + 3 ≤ D.occ u.1
        + min 2 ((G (SQ_row true u)).filter
            (fun v => D.pattern.double (SQ_row true u) v = true)).card := by
    intro u hu hne
    obtain ⟨w, ⟨⟨-, s, hs⟩, -, hwΓ⟩, hlt⟩ := closer u.1 hu hne
    obtain ⟨h1, h2, h3, h4⟩ := hD.sq_corners s
    have hsu : D.x s = u.1 ∨ D.y s = u.1 := by
      rcases hs with ⟨h, -⟩ | ⟨-, h⟩
      exacts [Or.inl h, Or.inr h]
    have hwa : D.corner w (D.a s) = true := by
      rcases hs with ⟨-, h⟩ | ⟨h, -⟩
      exacts [h ▸ h3, h ▸ h1]
    have hwb : D.corner w (D.b s) = true := by
      rcases hs with ⟨-, h⟩ | ⟨h, -⟩
      exacts [h ▸ h4, h ▸ h2]
    refine SQ_loss_earlier D hD true u (hred.1 u.1 u.2) ord _ (hG _) s hsu w hwa hwb
      (SQ_row true ⟨w, ne_pr w hwΓ⟩) (hord _ _ ?_)
      (fun v hv hc => SQ_copy_mono D true u ⟨w, ne_pr w hwΓ⟩ v hv hc)
    rw [fin1 u hu, fin1 ⟨w, ne_pr w hwΓ⟩ hwΓ]
    exact hlt
  let z : {u : ρ // u ≠ D.pr} := ⟨u0, ne_pr u0 hu0⟩
  have loss1 : ∀ u : {u : ρ // u ≠ D.pr}, (G (SQ_row true u)).card + 3 ≤ D.occ u.1
      + min 2 ((G (SQ_row true u)).filter
          (fun v => D.pattern.double (SQ_row true u) v = true)).card
      + (if u = z then 2 else 0) := by
    intro u
    by_cases e : u = z
    · subst e
      have := SQ_loss_first D hD true z (hred.1 z.1 z.2) (G (SQ_row true z))
        (fun v hv => (hG _ v hv).1)
      simp only [↓reduceIte]
      omega
    · simp only [e, ↓reduceIte, Nat.add_zero]
      by_cases hu : u.1 ∈ Γ
      · exact lossΓ u hu (fun h => e (Subtype.ext h))
      · exact lossOut true u (fun h => hu h.2)
  -- the root
  let W : Finset {v : κ // v ≠ D.pc} :=
    Finset.univ.filter (fun a => D.odd D.pr a.1 = true)
  have second : ∀ a ∈ W, (some (Sum.inr a) : Option (_ ⊕ _))
      ∈ (G none).filter (fun v => D.pattern.double none v = true) := by
    intro a ha
    have hodd : D.odd D.pr a.1 = true := (Finset.mem_filter.1 ha).2
    refine Finset.mem_filter.2 ⟨hGmem none _ (F_corner_of_odd D hD _ _ hodd) ?_, hodd⟩
    intro y hy
    rcases y with _ | (u | u)
    · exact le_rfl
    · exact absurd hy Bool.false_ne_true
    · refine (hord _ (SQ_row false u) ?_).le
      rw [froot, fout false u (fun h => Bool.false_ne_true h.1)]
      have := pos u
      omega
  have vcard : W.card ≤ ((G none).filter (fun v => D.pattern.double none v = true)).card :=
    Finset.card_le_card_of_injOn (fun a => some (Sum.inr a)) second
      (fun a _ a' _ h => Sum.inr.inj (Option.some.inj h))
  let J : Finset κ := Finset.univ.filter (fun v => ∃ s u, u ∈ Γ ∧
    ((D.x s = D.pr ∧ D.y s = u) ∨ (D.x s = u ∧ D.y s = D.pr)) ∧ (D.a s = v ∨ D.b s = v))
  have hJ : D.joinCols Γ = J.card := by
    unfold GDiagram.joinCols
    congr
  let σ : κ → Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc}) := fun v =>
    if h : v = D.pc then none else some (Sum.inl ⟨v, h⟩)
  have σproj : ∀ v, SQ_proj D.pc (σ v) = v := by
    intro v
    by_cases h : v = D.pc
    · simp only [σ, dite_eq_left h]
      exact h.symm
    · simp only [σ, dite_eq_right h]
      rfl
  have hJK : ∀ v ∈ J, SQ_K D none (σ v) = true ∧ σ v ∉ G none := by
    intro v hv
    obtain ⟨s, u, hu, hs, hab⟩ := (Finset.mem_filter.1 hv).2
    obtain ⟨h1, h2, h3, h4⟩ := hD.sq_corners s
    have hpr : D.corner D.pr v = true := by
      rcases hs with ⟨h, -⟩ | ⟨-, h⟩ <;> rcases hab with k | k <;> rw [← h, ← k] <;> assumption
    have hcu : D.corner u v = true := by
      rcases hs with ⟨-, h⟩ | ⟨h, -⟩ <;> rcases hab with k | k <;> rw [← h, ← k] <;> assumption
    refine ⟨?_, ?_⟩
    · change D.corner D.pr (SQ_proj D.pc (σ v)) = true
      rw [σproj]
      exact hpr
    · intro hm
      let u' : {u : ρ // u ≠ D.pr} := ⟨u, ne_pr u hu⟩
      have hK : SQ_K D (SQ_row true u') (σ v) = true := by
        by_cases h : v = D.pc
        · simp only [σ, dite_eq_left h]
          change D.corner u D.pc = true
          rw [← h]
          exact hcu
        · simp only [σ, dite_eq_right h]
          exact hcu
      have hle := (hG none _ hm).2 _ hK
      have hlt : ord (SQ_row true u') < ord none := by
        refine hord _ _ ?_
        rw [froot, fin1 u' hu]
        exact hN _
      exact absurd hlt (not_lt.2 hle)
  have gcard : (G none).card + J.card
      ≤ (Finset.univ.filter (fun v => SQ_K D none v = true)).card := by
    have inj : Set.InjOn σ (J : Set κ) := fun a _ b _ h => by
      have := congrArg (SQ_proj D.pc) h
      rwa [σproj, σproj] at this
    have dis : Disjoint (G none) (J.image σ) := by
      refine Finset.disjoint_right.2 fun w hw => ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      exact (hJK v hv).2
    have sub : G none ∪ J.image σ ⊆ Finset.univ.filter (fun v => SQ_K D none v = true) := by
      intro w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.1 hw with h | h
      · exact (hG none w h).1
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
        exact (hJK v hv).1
    have := Finset.card_le_card sub
    rwa [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn inj] at this
  have hroot : (G none).card + 4
      ≤ min 2 ((G none).filter (fun v => D.pattern.double none v = true)).card
        + 2 * D.occ D.pr := by
    have hrc' := SQ_root_card D hD
    have hp := SQ_pdeg_pin D
    have hnb : D.nbhd D.pr = F_nbrs D D.pr := rfl
    have ht := htest
    unfold GDiagram.testValue at ht
    rw [hJ, hnb] at ht
    change D.pdeg D.pr = W.card + _ at hp
    have hw : (D.pdeg D.pr : ℤ) - (if D.odd D.pr D.pc = true then 1 else 0) = (W.card : ℤ) := by
      rw [hp]
      push_cast
      ring
    rw [hw] at ht
    omega
  refine SQ_finish D M ord S (fun x => (G x).card)
    (fun x => min 2 ((G x).filter (fun v => D.pattern.double x v = true)).card)
    hGsum hU (fun u => if u = z then 2 else 0) loss1
    (fun u => lossOut false u (fun h => Bool.false_ne_true h.1)) ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  omega

/-- A balanced reduced diagram passes the test, admits a local change or a leaf deletion,
or has only row bridges at pr. -/
theorem GDiagram.balanced_cases {ρ κ ι : Type*}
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
  exact BC_balanced_cases D hD hred hr hrc


end
end HadamardRecovery
end
