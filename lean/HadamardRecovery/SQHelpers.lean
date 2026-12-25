module

public import Mathlib
public import HadamardRecovery.GDiagramBasic
public import HadamardRecovery.FHelpers

/-! Helpers: the doubled corner relation, first-seen selection and per-row loss. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ} {ρ κ ι : Type*}

/-- The original column of a doubled column. -/
def SQ_proj (pc : κ) (v : Option ({v : κ // v ≠ pc} ⊕ {v : κ // v ≠ pc})) : κ :=
  v.elim pc (Sum.elim Subtype.val Subtype.val)

/-- The copy of a free row: `true` is the first copy. -/
def SQ_row {α : Type*} (b : Bool) (u : α) : Option (α ⊕ α) :=
  some (cond b (Sum.inl u) (Sum.inr u))

/-- Corners of the doubled diagram. -/
def SQ_K (D : GDiagram ρ κ ι) :
    Option ({u : ρ // u ≠ D.pr} ⊕ {u : ρ // u ≠ D.pr}) →
      Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc}) → Bool
  | none, v => D.corner D.pr (SQ_proj D.pc v)
  | some (Sum.inl u), none => D.corner u.1 D.pc
  | some (Sum.inl u), some (Sum.inl a) => D.corner u.1 a.1
  | some (Sum.inl _), some (Sum.inr _) => false
  | some (Sum.inr u), none => D.corner u.1 D.pc
  | some (Sum.inr _), some (Sum.inl _) => false
  | some (Sum.inr u), some (Sum.inr a) => D.corner u.1 a.1

lemma SQ_copy_corner (D : GDiagram ρ κ ι) (b : Bool) (u : {u : ρ // u ≠ D.pr})
    (v : Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc}))
    (h : SQ_K D (SQ_row b u) v = true) : D.corner u.1 (SQ_proj D.pc v) = true := by
  cases b <;> rcases v with _ | (a | a) <;>
    first
      | exact h
      | exact absurd h Bool.false_ne_true

lemma SQ_copy_mono (D : GDiagram ρ κ ι) (b : Bool) (u w : {u : ρ // u ≠ D.pr})
    (v : Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc}))
    (h : SQ_K D (SQ_row b u) v = true) (hw : D.corner w.1 (SQ_proj D.pc v) = true) :
    SQ_K D (SQ_row b w) v = true := by
  cases b <;> rcases v with _ | (a | a) <;>
    first
      | exact hw
      | exact absurd h Bool.false_ne_true

lemma SQ_copy_inj (D : GDiagram ρ κ ι) (b : Bool) (u : {u : ρ // u ≠ D.pr})
    (v v' : Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc}))
    (h : SQ_K D (SQ_row b u) v = true) (h' : SQ_K D (SQ_row b u) v' = true)
    (e : SQ_proj D.pc v = SQ_proj D.pc v') : v = v' := by
  cases b <;> rcases v with _ | (a | a) <;> rcases v' with _ | (a' | a') <;>
    first
      | rfl
      | exact absurd h Bool.false_ne_true
      | exact absurd h' Bool.false_ne_true
      | exact absurd e.symm a'.2
      | exact absurd e a.2
      | exact congrArg (fun z => some (Sum.inl z)) (Subtype.ext e)
      | exact congrArg (fun z => some (Sum.inr z)) (Subtype.ext e)

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

omit [Fintype ρ] [Fintype κ] [DecidableEq ι] in
lemma SQ_copy_odd (D : GDiagram ρ κ ι) (b : Bool) (u : {u : ρ // u ≠ D.pr})
    (v : Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc}))
    (h : SQ_K D (SQ_row b u) v = true) :
    D.pattern.double (SQ_row b u) v = D.odd u.1 (SQ_proj D.pc v) := by
  cases b <;> rcases v with _ | (a | a) <;>
    first
      | rfl
      | exact absurd h Bool.false_ne_true

lemma SQ_odd_K (D : GDiagram ρ κ ι) (hD : D.Admissible)
    (x : Option ({u : ρ // u ≠ D.pr} ⊕ {u : ρ // u ≠ D.pr}))
    (v : Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc}))
    (h : D.pattern.double x v = true) : SQ_K D x v = true := by
  rcases x with _ | (u | u) <;> rcases v with _ | (a | a) <;>
    first
      | exact absurd h Bool.false_ne_true
      | exact F_corner_of_odd D hD _ _ h

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
lemma SQ_col_corner (D : GDiagram ρ κ ι) (hD : D.Admissible) (v : κ) (hv : v ≠ D.pc) :
    ∃ u, D.corner u v = true := by
  have path := hD.corner_conn (Sum.inr v) (Sum.inr D.pc)
  rcases path.cases_head with e | ⟨c, hc, -⟩
  · exact absurd (Sum.inr.inj e) hv
  · rcases c with c | c
    · exact ⟨c, hc⟩
    · exact hc.elim

omit [Fintype ρ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
lemma SQ_has_K (D : GDiagram ρ κ ι) (hD : D.Admissible)
    (v : Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc})) : ∃ x, SQ_K D x v = true := by
  rcases v with _ | (a | a)
  · exact ⟨none, hD.pin_corner⟩
  · obtain ⟨u, hu⟩ := SQ_col_corner D hD a.1 a.2
    by_cases h : u = D.pr
    · exact ⟨none, show D.corner D.pr a.1 = true by rw [← h]; exact hu⟩
    · exact ⟨some (Sum.inl ⟨u, h⟩), hu⟩
  · obtain ⟨u, hu⟩ := SQ_col_corner D hD a.1 a.2
    by_cases h : u = D.pr
    · exact ⟨none, show D.corner D.pr a.1 = true by rw [← h]; exact hu⟩
    · exact ⟨some (Sum.inr ⟨u, h⟩), hu⟩

/-- First-seen selection: each column is owned by its first corner row. -/
lemma SQ_select {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (odd K : α → β → Bool) (hoK : ∀ x v, odd x v = true → K x v = true)
    (hK : ∀ v, ∃ x, K x v = true) {R : ℕ} (ord : α ≃ Fin R) :
    ∃ (G : α → Finset β) (S : Selection odd ord),
      (∀ x v, v ∈ G x → K x v = true ∧ ∀ y, K y v = true → ord x ≤ ord y) ∧
      (∀ x v, K x v = true → (∀ y, K y v = true → ord x ≤ ord y) → v ∈ G x) ∧
      (∑ x, (G x).card = Fintype.card β) ∧
      S.U.card = ∑ x, min 2 ((G x).filter (fun v => odd x v = true)).card := by
  classical
  have ex : ∀ v, ∃ x, K x v = true ∧ ∀ y, K y v = true → ord x ≤ ord y := by
    intro v
    have hne : (Finset.univ.filter (fun x => K x v = true)).Nonempty := by
      obtain ⟨x, hx⟩ := hK v
      exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ ord hne
    exact ⟨x, (Finset.mem_filter.1 hx).2,
      fun y hy => hmin y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)⟩
  choose t tK tmin using ex
  let G : α → Finset β := fun x => Finset.univ.filter (fun v => t v = x)
  let V : α → Finset β := fun x => (G x).filter (fun v => odd x v = true)
  have pick : ∀ x, ∃ W, W ⊆ V x ∧ W.card = min 2 (V x).card := fun x =>
    Finset.exists_subset_card_eq (min_le_right _ _)
  choose W hWV hWc using pick
  have Wt : ∀ x v, v ∈ W x → t v = x ∧ odd x v = true := by
    intro x v hv
    have h1 := Finset.mem_filter.1 (hWV x hv)
    exact ⟨(Finset.mem_filter.1 h1.1).2, h1.2⟩
  have Ucard : (Finset.univ.biUnion W).card = ∑ x, min 2 (V x).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun x _ => hWc x
    · intro x _ x' _ hxx
      refine Finset.disjoint_left.2 fun v hv hv' => hxx ?_
      exact (Wt x v hv).1.symm.trans (Wt x' v hv').1
  let S : Selection odd ord :=
    { U := Finset.univ.biUnion W
      t := t
      t_odd := by
        intro a ha
        obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 ha
        obtain ⟨h1, h2⟩ := Wt x a hx
        rw [h1]; exact h2
      t_first := by
        intro a _ y hy
        exact tmin a y (hoK y a hy)
      two := by
        intro x
        have hsub : (Finset.univ.biUnion W).filter (fun a => t a = x) ⊆ W x := by
          intro a ha
          obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
          obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.1 ha1
          have e : u = x := (Wt u a hu).1.symm.trans ha2
          exact e ▸ hu
        refine (Finset.card_le_card hsub).trans ?_
        rw [hWc x]
        exact min_le_left _ _ }
  refine ⟨G, S, ?_, ?_, ?_, Ucard⟩
  · intro x v hv
    have h : t v = x := (Finset.mem_filter.1 hv).2
    subst h
    exact ⟨tK v, tmin v⟩
  · intro x v hx hmin
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ord.injective ?_⟩
    exact le_antisymm (tmin v x hx) (hmin _ (tK v))
  · have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset β)) (t := (Finset.univ : Finset α)) (f := t)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at h
    exact h.symm

/-- The columns owned by a free row, in terms of the original diagram. -/
lemma SQ_row_basic (D : GDiagram ρ κ ι) (hD : D.Admissible) (b : Bool)
    (u : {u : ρ // u ≠ D.pr}) (hu : 4 ≤ D.pdeg u.1)
    (G : Finset (Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc})))
    (hG : ∀ v ∈ G, SQ_K D (SQ_row b u) v = true) :
    G.card + 3 ≤ D.occ u.1 + (G.filter (fun v => D.pattern.double (SQ_row b u) v = true)).card ∧
      G.image (SQ_proj D.pc) ⊆ F_nbrs D u.1 ∧ (G.image (SQ_proj D.pc)).card = G.card := by
  have inj : Set.InjOn (SQ_proj D.pc) (G : Set _) := fun v hv v' hv' e =>
    SQ_copy_inj D b u v v' (hG v hv) (hG v' hv') e
  have img : G.image (SQ_proj D.pc) ⊆ F_nbrs D u.1 := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, SQ_copy_corner D b u v (hG v hv)⟩
  refine ⟨?_, img, Finset.card_image_of_injOn inj⟩
  obtain ⟨V, hV⟩ : ∃ V, V = G.filter (fun v => D.pattern.double (SQ_row b u) v = true) := ⟨_, rfl⟩
  rw [← hV]
  have hVG : V ⊆ G := hV ▸ Finset.filter_subset _ _
  let O : Finset κ := Finset.univ.filter (fun c => D.odd u.1 c = true)
  have hO : O ⊆ F_nbrs D u.1 := by
    intro c hc
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      F_corner_of_odd D hD u.1 c (Finset.mem_filter.1 hc).2⟩
  have imD : (G \ V).image (SQ_proj D.pc) ⊆ F_nbrs D u.1 \ O := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨hvG, hvV⟩ := Finset.mem_sdiff.1 hv
    refine Finset.mem_sdiff.2 ⟨img (Finset.mem_image_of_mem _ hvG), ?_⟩
    intro h
    refine hvV ?_
    rw [hV]
    refine Finset.mem_filter.2 ⟨hvG, ?_⟩
    rw [SQ_copy_odd D b u v (hG v hvG)]
    exact (Finset.mem_filter.1 h).2
  have h3 := Finset.card_le_card imD
  rw [Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.2 Finset.sdiff_subset))] at h3
  have h4 := Finset.card_sdiff_add_card_eq_card hO
  have h5 : 4 ≤ O.card := hu
  have h6 := (F_link_size D hD u.1).1
  have h7 := Finset.card_sdiff_add_card_eq_card hVG
  omega

/-- The first row visited loses at most `occ - 1`. -/
lemma SQ_loss_first (D : GDiagram ρ κ ι) (hD : D.Admissible) (b : Bool)
    (u : {u : ρ // u ≠ D.pr}) (hu : 4 ≤ D.pdeg u.1)
    (G : Finset (Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc})))
    (hG : ∀ v ∈ G, SQ_K D (SQ_row b u) v = true) :
    G.card + 1 ≤ D.occ u.1
      + min 2 (G.filter (fun v => D.pattern.double (SQ_row b u) v = true)).card := by
  obtain ⟨h1, h2, h3⟩ := SQ_row_basic D hD b u hu G hG
  have h4 := Finset.card_le_card h2
  have h5 := (F_link_size D hD u.1).1
  omega

/-- A row sharing a square with an earlier row loses at most `occ - 3`. -/
lemma SQ_loss_earlier (D : GDiagram ρ κ ι) (hD : D.Admissible) (b : Bool)
    (u : {u : ρ // u ≠ D.pr}) (hu : 4 ≤ D.pdeg u.1)
    {R : ℕ} (ord : Option ({u : ρ // u ≠ D.pr} ⊕ {u : ρ // u ≠ D.pr}) ≃ Fin R)
    (G : Finset (Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc})))
    (hG : ∀ v ∈ G, SQ_K D (SQ_row b u) v = true ∧
      ∀ y, SQ_K D y v = true → ord (SQ_row b u) ≤ ord y)
    (s : ι) (hsu : D.x s = u.1 ∨ D.y s = u.1) (w : ρ)
    (hwa : D.corner w (D.a s) = true) (hwb : D.corner w (D.b s) = true)
    (x' : Option ({u : ρ // u ≠ D.pr} ⊕ {u : ρ // u ≠ D.pr}))
    (hx' : ord x' < ord (SQ_row b u))
    (hmono : ∀ v, SQ_K D (SQ_row b u) v = true → D.corner w (SQ_proj D.pc v) = true →
      SQ_K D x' v = true) :
    G.card + 3 ≤ D.occ u.1
      + min 2 (G.filter (fun v => D.pattern.double (SQ_row b u) v = true)).card := by
  obtain ⟨h1, h2, h3⟩ := SQ_row_basic D hD b u hu G (fun v hv => (hG v hv).1)
  have notin : ∀ c, D.corner w c = true → c ∉ G.image (SQ_proj D.pc) := by
    intro c hc h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
    have hle := (hG v hv).2 x' (hmono v (hG v hv).1 hc)
    exact absurd hx' (not_lt.2 hle)
  have imG : G.image (SQ_proj D.pc) ⊆ F_nbrs D u.1 \ {D.a s, D.b s} := by
    intro c hc
    refine Finset.mem_sdiff.2 ⟨h2 hc, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => notin _ hwa (e ▸ hc), fun e => notin _ hwb (e ▸ hc)⟩
  have hpair : {D.a s, D.b s} ⊆ F_nbrs D u.1 := by
    intro c hc
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨k1, k2, k3, k4⟩ := hD.sq_corners s
    rcases hsu with e | e <;> rcases hc with rfl | rfl <;> rw [← e] <;> assumption
  have Gcard : G.card + 1 ≤ D.occ u.1 := by
    have j1 := Finset.card_le_card imG
    rw [h3] at j1
    have j2 := Finset.card_sdiff_add_card_eq_card hpair
    have hL := F_link_size D hD u.1
    by_cases e : D.a s = D.b s
    · have j3 := hL.2 s hsu e
      have j4 : ({D.a s, D.b s} : Finset κ).card = 1 := by simp [e]
      omega
    · have j3 := hL.1
      have j4 : ({D.a s, D.b s} : Finset κ).card = 2 := Finset.card_pair e
      omega
  omega

/-- A square through `u` and a row closer to the pin. -/
lemma SQ_closer (D : GDiagram ρ κ ι) (hD : D.Admissible) (u : ρ) (hu : u ≠ D.pr) :
    ∃ s w, (D.x s = u ∨ D.y s = u) ∧ D.corner w (D.a s) = true ∧ D.corner w (D.b s) = true ∧
      (F_rowGraph D).dist D.pr w < (F_rowGraph D).dist D.pr u := by
  obtain ⟨w, ⟨-, s, hs⟩, hlt⟩ := F_exists_closer D hD D.pr u hu
  obtain ⟨h1, h2, h3, h4⟩ := hD.sq_corners s
  refine ⟨s, w, ?_, ?_, ?_, hlt⟩
  · rcases hs with ⟨h, -⟩ | ⟨-, h⟩
    exacts [Or.inl h, Or.inr h]
  · rcases hs with ⟨-, h⟩ | ⟨h, -⟩
    exacts [h ▸ h3, h ▸ h1]
  · rcases hs with ⟨-, h⟩ | ⟨h, -⟩
    exacts [h ▸ h4, h ▸ h2]

/-- Loss `occ - 3` for a row whose order refines the distance to the pin. -/
lemma SQ_loss_dist (D : GDiagram ρ κ ι) (hD : D.Admissible) (b : Bool)
    (u : {u : ρ // u ≠ D.pr}) (hu : 4 ≤ D.pdeg u.1)
    {R : ℕ} (ord : Option ({u : ρ // u ≠ D.pr} ⊕ {u : ρ // u ≠ D.pr}) ≃ Fin R)
    (G : Finset (Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc})))
    (hG : ∀ v ∈ G, SQ_K D (SQ_row b u) v = true ∧
      ∀ y, SQ_K D y v = true → ord (SQ_row b u) ≤ ord y)
    (hroot : ord none < ord (SQ_row b u))
    (hstep : ∀ w : {u : ρ // u ≠ D.pr},
      (F_rowGraph D).dist D.pr w.1 < (F_rowGraph D).dist D.pr u.1 →
        ord (SQ_row b w) < ord (SQ_row b u)) :
    G.card + 3 ≤ D.occ u.1
      + min 2 (G.filter (fun v => D.pattern.double (SQ_row b u) v = true)).card := by
  obtain ⟨s, w, hsu, hwa, hwb, hlt⟩ := SQ_closer D hD u.1 u.2
  by_cases h : w = D.pr
  · subst h
    exact SQ_loss_earlier D hD b u hu ord G hG s hsu D.pr hwa hwb none hroot
      (fun _ _ hc => hc)
  · exact SQ_loss_earlier D hD b u hu ord G hG s hsu w hwa hwb (SQ_row b ⟨w, h⟩)
      (hstep ⟨w, h⟩ hlt) (fun v hv hc => SQ_copy_mono D b u ⟨w, h⟩ v hv hc)

omit [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] in
/-- The doubled root has at most `2s - 1` corners. -/
lemma SQ_root_card (D : GDiagram ρ κ ι) (hD : D.Admissible) :
    (Finset.univ.filter (fun v => SQ_K D none v = true)).card + 1
      ≤ 2 * (F_nbrs D D.pr).card := by
  let A : Finset {v : κ // v ≠ D.pc} :=
    Finset.univ.filter (fun a => D.corner D.pr a.1 = true)
  have hA : A.card + 1 ≤ (F_nbrs D D.pr).card := by
    have hle : A.card ≤ ((F_nbrs D D.pr).erase D.pc).card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun v hv => ?_)
        Subtype.val_injective.injOn
      refine Finset.mem_erase.2 ⟨v.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      exact (Finset.mem_filter.1 hv).2
    have hpc : D.pc ∈ F_nbrs D D.pr :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hD.pin_corner⟩
    have h1 := Finset.card_erase_add_one hpc
    omega
  have sub : Finset.univ.filter (fun v => SQ_K D none v = true)
      ⊆ insert none ((A.disjSum A).image some) := by
    intro v hv
    have h := (Finset.mem_filter.1 hv).2
    rcases v with _ | (a | a)
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.2 ?_))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.inr_mem_disjSum.2 ?_))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_insert_le (none : Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc}))
    ((A.disjSum A).image some)
  have h3 : ((A.disjSum A).image some).card ≤ (A.disjSum A).card := Finset.card_image_le
  rw [Finset.card_disjSum] at h3
  omega

/-- The counting that turns row losses into the gain needed by C2. -/
lemma SQ_finish (D : GDiagram ρ κ ι) (M : SignHadamard n) {R : ℕ}
    (ord : Option ({u : ρ // u ≠ D.pr} ⊕ {u : ρ // u ≠ D.pr}) ≃ Fin R)
    (S : Selection D.pattern.double ord)
    (g m : Option ({u : ρ // u ≠ D.pr} ⊕ {u : ρ // u ≠ D.pr}) → ℕ)
    (hg : ∑ x, g x = Fintype.card (Option ({v : κ // v ≠ D.pc} ⊕ {v : κ // v ≠ D.pc})))
    (hm : S.U.card = ∑ x, m x)
    (e : {u : ρ // u ≠ D.pr} → ℕ)
    (h1 : ∀ u, g (SQ_row true u) + 3 ≤ D.occ u.1 + m (SQ_row true u) + e u)
    (h2 : ∀ u, g (SQ_row false u) + 3 ≤ D.occ u.1 + m (SQ_row false u))
    (hroot : g none + ∑ u, e u + 2 * Fintype.card {v : κ // v ≠ D.pc} + 2
      ≤ m none + 2 * D.occ D.pr + 2 * Fintype.card {u : ρ // u ≠ D.pr}) :
    ∑ i, ∑ j, (D.eval M i j) ^ 2 ≤ Real.sqrt n := by
  refine GDiagram.sq_of_selection D ord S ?_ M
  have s1 := Finset.sum_le_sum (s := Finset.univ) fun u _ => h1 u
  have s2 := Finset.sum_le_sum (s := Finset.univ) fun u _ => h2 u
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at s1 s2
  have split : ∀ f : Option ({u : ρ // u ≠ D.pr} ⊕ {u : ρ // u ≠ D.pr}) → ℕ,
      ∑ x, f x = f none + (∑ u, f (SQ_row true u) + ∑ u, f (SQ_row false u)) := by
    intro f
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    rfl
  rw [split] at hg hm
  rw [Fintype.card_option, Fintype.card_sum] at hg
  have occ_total : D.occ D.pr + ∑ u : {u : ρ // u ≠ D.pr}, D.occ u.1 = 2 * Fintype.card ι := by
    rw [← F_sum_occ D, ← Finset.add_sum_erase Finset.univ (fun u => D.occ u) (Finset.mem_univ D.pr),
      Finset.sum_subtype (Finset.univ.erase D.pr) (p := fun u => u ≠ D.pr) (by simp)
        (fun u => D.occ u)]
  omega

omit [Fintype ρ] [DecidableEq ι] in
/-- Every column degree at a row adds to twice its occurrence count. -/
lemma SQ_sum_uses (D : GDiagram ρ κ ι) (u : ρ) : ∑ v, D.uses u v = 2 * D.occ u := by
  have hand : ∀ (P : Prop) [Decidable P] (q : κ),
      (∑ v, if P ∧ q = v then 1 else 0 : ℕ) = if P then 1 else 0 := by
    intro P _ q
    by_cases h : P <;> simp [h]
  unfold GDiagram.uses GDiagram.occ
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.sum_add_distrib, hand]
  omega

omit [Fintype ρ] [DecidableEq ι] in
/-- An even link at an occupied row has no more vertices than occurrences. -/
lemma SQ_even_link (D : GDiagram ρ κ ι) (hD : D.Admissible) (u : ρ) (hocc : 1 ≤ D.occ u)
    (heven : ∀ v, D.odd u v = false) : (F_nbrs D u).card ≤ D.occ u := by
  by_contra hlt
  have two : ∀ v ∈ F_nbrs D u, 2 ≤ D.uses u v := by
    intro v hv
    have hcv : D.corner u v = true := (Finset.mem_filter.1 hv).2
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (s := F_nbrs D u) (by omega) v
    have hcw : D.corner u w = true := (Finset.mem_filter.1 hw).2
    have pos : 1 ≤ D.uses u v := by
      rcases (hD.row_link_conn u v w hcv hcw).cases_head with e | ⟨c, ⟨s, hs, hc⟩, -⟩
      · exact absurd e.symm hwv
      · unfold GDiagram.uses
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
        rcases hs with hs | hs <;> rcases hc with ⟨k, -⟩ | ⟨-, k⟩ <;>
          simp only [hs, k, and_self, ↓reduceIte] <;> omega
    have ev : D.uses u v % 2 ≠ 1 := by
      have := heven v
      unfold GDiagram.odd at this
      exact of_decide_eq_false this
    omega
  have h1 := Finset.sum_le_sum two
  rw [Finset.sum_const, smul_eq_mul] at h1
  have h2 := Finset.sum_le_sum_of_subset (f := fun v => D.uses u v)
    (Finset.subset_univ (F_nbrs D u))
  rw [SQ_sum_uses] at h2
  omega

omit [Fintype ρ] [DecidableEq ι] in
/-- The number of odd free columns at the pin row. -/
lemma SQ_pdeg_pin (D : GDiagram ρ κ ι) :
    D.pdeg D.pr = (Finset.univ.filter (fun a : {v : κ // v ≠ D.pc} => D.odd D.pr a.1 = true)).card
      + (if D.odd D.pr D.pc = true then 1 else 0) := by
  obtain ⟨W, hW⟩ : ∃ W, W = Finset.univ.filter
    (fun a : {v : κ // v ≠ D.pc} => D.odd D.pr a.1 = true) := ⟨_, rfl⟩
  rw [← hW]
  have h : (Finset.univ.filter (fun v => D.odd D.pr v = true)).erase D.pc
      = W.image Subtype.val := by
    ext v
    rw [Finset.mem_erase, Finset.mem_image, hW]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨v, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h2).2⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ha).2⟩⟩
  have hc := congrArg Finset.card h
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  unfold GDiagram.pdeg
  by_cases e : D.odd D.pr D.pc = true
  · have hm : D.pc ∈ Finset.univ.filter (fun v => D.odd D.pr v = true) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩
    have := Finset.card_erase_add_one hm
    simp only [e, ↓reduceIte]
    omega
  · have hm : D.pc ∉ Finset.univ.filter (fun v => D.odd D.pr v = true) :=
      fun hm => e (Finset.mem_filter.1 hm).2
    rw [Finset.erase_eq_of_notMem hm] at hc
    simp only [e, Bool.false_eq_true, ↓reduceIte]
    omega

end
end HadamardRecovery
end
