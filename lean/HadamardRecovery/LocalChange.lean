module

public import Mathlib
public import HadamardRecovery.SqDefs
public import HadamardRecovery.GDiagramBasic
public import HadamardRecovery.LCHelpers

/-! Reorientation, the local change and leaf deletion. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ}

/-- Reorientation preserves the value. -/
theorem GDiagram.eval_reorient {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (s0 : ι) (swapR swapC : Bool) (M : SignHadamard n) (i j : Fin n) :
    (D.reorient s0 swapR swapC).eval M i j = D.eval M i j := by
  unfold GDiagram.eval
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  refine ite_congr rfl (fun _ => Finset.prod_congr rfl fun s _ => ?_) (fun _ => rfl)
  rcases LC_rows D s0 swapR swapC s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases LC_cols D s0 swapR swapC s with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4] <;> unfold squareSign <;> ring

/-- Reorientation preserves and reflects admissibility. -/
theorem GDiagram.admissible_reorient {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (s0 : ι) (swapR swapC : Bool) :
    (D.reorient s0 swapR swapC).Admissible ↔ D.Admissible := by
  have hcor : (D.reorient s0 swapR swapC).cornerAdj = D.cornerAdj := by
    funext p q
    rcases p with u | v <;> rcases q with u' | v' <;> rfl
  have hrow : (D.reorient s0 swapR swapC).rowLinkAdj = D.rowLinkAdj := by
    funext u p q
    refine propext (exists_congr fun s => ?_)
    rcases LC_rows D s0 swapR swapC s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases LC_cols D s0 swapR swapC s with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h1, h2, h3, h4] <;> tauto
  have hcol : (D.reorient s0 swapR swapC).colLinkAdj = D.colLinkAdj := by
    funext v p q
    refine propext (exists_congr fun s => ?_)
    rcases LC_rows D s0 swapR swapC s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases LC_cols D s0 swapR swapC s with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h1, h2, h3, h4] <;> tauto
  have hsq : ∀ s,
      (D.corner ((D.reorient s0 swapR swapC).x s) ((D.reorient s0 swapR swapC).a s) = true ∧
        D.corner ((D.reorient s0 swapR swapC).x s) ((D.reorient s0 swapR swapC).b s) = true ∧
        D.corner ((D.reorient s0 swapR swapC).y s) ((D.reorient s0 swapR swapC).a s) = true ∧
        D.corner ((D.reorient s0 swapR swapC).y s) ((D.reorient s0 swapR swapC).b s) = true) ↔
      (D.corner (D.x s) (D.a s) = true ∧ D.corner (D.x s) (D.b s) = true ∧
        D.corner (D.y s) (D.a s) = true ∧ D.corner (D.y s) (D.b s) = true) := by
    intro s
    rcases LC_rows D s0 swapR swapC s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases LC_cols D s0 swapR swapC s with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h1, h2, h3, h4] <;> tauto
  constructor
  · intro h
    refine ⟨h.pin_corner, fun s => (hsq s).1 (h.sq_corners s), ?_, ?_, ?_⟩
    · rw [← hcor]
      exact h.corner_conn
    · rw [← hrow]
      exact h.row_link_conn
    · rw [← hcol]
      exact h.col_link_conn
  · intro h
    refine ⟨h.pin_corner, fun s => (hsq s).2 (h.sq_corners s), ?_, ?_, ?_⟩
    · rw [hcor]
      exact h.corner_conn
    · rw [hrow]
      exact h.row_link_conn
    · rw [hcol]
      exact h.col_link_conn

/-- Reorientation preserves corner parity. -/
theorem GDiagram.odd_reorient {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (s0 : ι) (swapR swapC : Bool) (u : ρ) (v : κ) :
    (D.reorient s0 swapR swapC).odd u v = D.odd u v := by
  unfold GDiagram.odd
  rw [LC_uses_reorient]

/-- Reorientation preserves row occurrence counts. -/
theorem GDiagram.occ_reorient {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (s0 : ι) (swapR swapC : Bool) (u : ρ) :
    (D.reorient s0 swapR swapC).occ u = D.occ u := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases LC_rows D s0 swapR swapC s with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Nat.add_comm]

/-- Reorientation preserves column occurrence counts. -/
theorem GDiagram.occCol_reorient {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (s0 : ι) (swapR swapC : Bool) (v : κ) :
    (D.reorient s0 swapR swapC).occCol v = D.occCol v := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases LC_cols D s0 swapR swapC s with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h3, h4]
  · rw [h3, h4, Nat.add_comm]

/-- The local change preserves the value. -/
theorem GDiagram.eval_localChange {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (s1 s2 : ι) (x y : ρ) (a t b : κ) (hs12 : s1 ≠ s2)
    (hx1 : D.x s1 = D.pr) (hy1 : D.y s1 = x) (ha1 : D.a s1 = a) (hb1 : D.b s1 = t)
    (hx2 : D.x s2 = D.pr) (hy2 : D.y s2 = y) (ha2 : D.a s2 = t) (hb2 : D.b s2 = b)
    (hxp : x ≠ D.pr) (hyp : y ≠ D.pr) (htc : t ≠ D.pc) (hat : a ≠ t) (hbt : b ≠ t)
    (huses : D.uses D.pr t = 2)
    (M : SignHadamard n) (i j : Fin n) :
    (D.localChange s1 s2 x y a t b).eval M i j = D.eval M i j := by
  have _ := hxp
  have _ := hyp
  have _ := htc
  have _ := hat
  have _ := hbt
  have _ := huses
  have hsq : ∀ (u : Fin n) (v : Fin n), M.H u v * M.H u v = 1 := by
    intro u v
    rcases M.sign u v with h | h <;> rw [h] <;> norm_num
  unfold GDiagram.eval
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  rw [LC_prod_two s1 s2 hs12, LC_prod_two s1 s2 hs12 (fun s =>
    squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)))]
  congr 1
  · obtain ⟨e1, e2, e3, e4⟩ := LC_s1 D s1 s2 x y a t b
    obtain ⟨f1, f2, f3, f4⟩ := LC_s2 D s1 s2 x y a t b hs12
    rw [e1, e2, e3, e4, f1, f2, f3, f4, hx1, hy1, ha1, hb1, hx2, hy2, ha2, hb2]
    let C : ℝ := M.H (σ D.pr) (τ a) * M.H (σ D.pr) (τ b) * M.H (σ x) (τ a) * M.H (σ x) (τ t)
      * M.H (σ y) (τ t) * M.H (σ y) (τ b)
    have hnew : squareSign M (σ D.pr) (σ x) (τ a) (τ b) * squareSign M (σ x) (σ y) (τ t) (τ b)
        = C * (M.H (σ x) (τ b) * M.H (σ x) (τ b)) := by
      simp only [squareSign, C]
      ring
    have hold : squareSign M (σ D.pr) (σ x) (τ a) (τ t) * squareSign M (σ D.pr) (σ y) (τ t) (τ b)
        = C * (M.H (σ D.pr) (τ t) * M.H (σ D.pr) (τ t)) := by
      simp only [squareSign, C]
      ring
    rw [hnew, hold, hsq, hsq]
  · refine Finset.prod_congr rfl fun s hs => ?_
    obtain ⟨h1, h2⟩ := LC_mem_rest hs
    obtain ⟨e1, e2, e3, e4⟩ := LC_other D s1 s2 x y a t b s h1 h2
    rw [e1, e2, e3, e4]

/-- The local change preserves corner parity. -/
theorem GDiagram.odd_localChange {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (s1 s2 : ι) (x y : ρ) (a t b : κ) (hs12 : s1 ≠ s2)
    (hx1 : D.x s1 = D.pr) (hy1 : D.y s1 = x) (ha1 : D.a s1 = a) (hb1 : D.b s1 = t)
    (hx2 : D.x s2 = D.pr) (hy2 : D.y s2 = y) (ha2 : D.a s2 = t) (hb2 : D.b s2 = b)
    (hxp : x ≠ D.pr) (hyp : y ≠ D.pr) (htc : t ≠ D.pc) (hat : a ≠ t) (hbt : b ≠ t)
    (huses : D.uses D.pr t = 2) :
    ∀ u v, (D.localChange s1 s2 x y a t b).odd u v = D.odd u v := by
  have _ := hxp
  have _ := hyp
  have _ := htc
  have _ := hat
  have _ := hbt
  have _ := huses
  intro u v
  have key : (D.localChange s1 s2 x y a t b).uses u v + 2 * (if D.pr = u ∧ t = v then 1 else 0)
      = D.uses u v + 2 * (if x = u ∧ b = v then 1 else 0) := by
    change (∑ s, LC_t (D.localChange s1 s2 x y a t b) u v s) + _
      = (∑ s, LC_t D u v s) + _
    rw [LC_sum_two s1 s2 hs12, LC_sum_two s1 s2 hs12 (LC_t D u v)]
    have hrest : ∑ s ∈ (Finset.univ.erase s1).erase s2,
          LC_t (D.localChange s1 s2 x y a t b) u v s
        = ∑ s ∈ (Finset.univ.erase s1).erase s2, LC_t D u v s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      obtain ⟨h1, h2⟩ := LC_mem_rest hs
      obtain ⟨e1, e2, e3, e4⟩ := LC_other D s1 s2 x y a t b s h1 h2
      unfold LC_t
      rw [e1, e2, e3, e4]
    obtain ⟨e1, e2, e3, e4⟩ := LC_s1 D s1 s2 x y a t b
    obtain ⟨f1, f2, f3, f4⟩ := LC_s2 D s1 s2 x y a t b hs12
    rw [hrest]
    unfold LC_t
    rw [e1, e2, e3, e4, f1, f2, f3, f4, hx1, hy1, ha1, hb1, hx2, hy2, ha2, hb2]
    omega
  have hmod : (D.localChange s1 s2 x y a t b).uses u v % 2 = D.uses u v % 2 := by omega
  unfold GDiagram.odd
  rw [hmod]

/-- The local change preserves the reduced property. -/
theorem GDiagram.reduced_localChange {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (s1 s2 : ι) (x y : ρ) (a t b : κ) (hs12 : s1 ≠ s2)
    (hx1 : D.x s1 = D.pr) (hy1 : D.y s1 = x) (ha1 : D.a s1 = a) (hb1 : D.b s1 = t)
    (hx2 : D.x s2 = D.pr) (hy2 : D.y s2 = y) (ha2 : D.a s2 = t) (hb2 : D.b s2 = b)
    (hxp : x ≠ D.pr) (hyp : y ≠ D.pr) (htc : t ≠ D.pc) (hat : a ≠ t) (hbt : b ≠ t)
    (huses : D.uses D.pr t = 2)
    (hred : D.Reduced) :
    (D.localChange s1 s2 x y a t b).Reduced := by
  have hodd := GDiagram.odd_localChange D s1 s2 x y a t b hs12 hx1 hy1 ha1 hb1 hx2 hy2 ha2 hb2
    hxp hyp htc hat hbt huses
  constructor
  · intro u hu
    have h : (D.localChange s1 s2 x y a t b).pdeg u = D.pdeg u := by
      unfold GDiagram.pdeg
      simp only [hodd]
    rw [h]
    exact hred.1 u hu
  · intro v hv
    have h : (D.localChange s1 s2 x y a t b).transpose.pdeg v = D.transpose.pdeg v := by
      unfold GDiagram.pdeg
      simp only [LC_transpose_odd, hodd]
    rw [h]
    exact hred.2 v hv

/-- The local change preserves admissibility. -/
theorem GDiagram.admissible_localChange {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (s1 s2 : ι) (x y : ρ) (a t b : κ) (hs12 : s1 ≠ s2)
    (hx1 : D.x s1 = D.pr) (hy1 : D.y s1 = x) (ha1 : D.a s1 = a) (hb1 : D.b s1 = t)
    (hx2 : D.x s2 = D.pr) (hy2 : D.y s2 = y) (ha2 : D.a s2 = t) (hb2 : D.b s2 = b)
    (hxp : x ≠ D.pr) (hyp : y ≠ D.pr) (htc : t ≠ D.pc) (hat : a ≠ t) (hbt : b ≠ t)
    (huses : D.uses D.pr t = 2)
    (hD : D.Admissible) :
    (D.localChange s1 s2 x y a t b).Admissible := by
  let D' := D.localChange s1 s2 x y a t b
  obtain ⟨e1, e2, e3, e4⟩ := LC_s1 D s1 s2 x y a t b
  obtain ⟨f1, f2, f3, f4⟩ := LC_s2 D s1 s2 x y a t b hs12
  have hrest : ∀ s, s ≠ s1 → s ≠ s2 → ¬(D.x s = D.pr ∧ D.a s = t) ∧ ¬(D.x s = D.pr ∧ D.b s = t) ∧
      ¬(D.y s = D.pr ∧ D.a s = t) ∧ ¬(D.y s = D.pr ∧ D.b s = t) := by
    have h2 : ∑ s, LC_t D D.pr t s = 2 := huses
    have t1 : LC_t D D.pr t s1 = 1 := by
      unfold LC_t
      rw [hx1, hy1, ha1, hb1]
      simp [hat, hxp]
    have t2 : LC_t D D.pr t s2 = 1 := by
      unfold LC_t
      rw [hx2, hy2, ha2, hb2]
      simp [hbt, hyp]
    rw [LC_sum_two s1 s2 hs12, t1, t2] at h2
    have h0 : ∑ s ∈ (Finset.univ.erase s1).erase s2, LC_t D D.pr t s = 0 := by omega
    intro s hs1 hs2
    have hz : LC_t D D.pr t s = 0 := Finset.sum_eq_zero_iff.1 h0 s (by simp [hs1, hs2])
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp [LC_t, h.1, h.2] at hz
  have c1 := hD.sq_corners s1
  have c2 := hD.sq_corners s2
  rw [hx1, hy1, ha1, hb1] at c1
  rw [hx2, hy2, ha2, hb2] at c2
  obtain ⟨cpa, -, cxa, cxt⟩ := c1
  obtain ⟨-, cpb, cyt, cyb⟩ := c2
  have keep : ∀ u v, D.corner u v = true → ¬(u = D.pr ∧ v = t) → D'.corner u v = true :=
    fun u v h hn => (LC_corner D s1 s2 x y a t b u v).2 (Or.inl ⟨h, hn⟩)
  have nxb : D'.corner x b = true := (LC_corner D s1 s2 x y a t b x b).2 (Or.inr ⟨rfl, rfl⟩)
  have npa : D'.corner D.pr a = true := keep _ _ cpa (fun h => hat h.2)
  have npb : D'.corner D.pr b = true := keep _ _ cpb (fun h => hbt h.2)
  have nxa : D'.corner x a = true := keep _ _ cxa (fun h => hxp h.1)
  have nxt : D'.corner x t = true := keep _ _ cxt (fun h => hxp h.1)
  have nyt : D'.corner y t = true := keep _ _ cyt (fun h => hyp h.1)
  have nyb : D'.corner y b = true := keep _ _ cyb (fun h => hyp h.1)
  -- edges of the new links coming from the two changed squares
  have r1 : ∀ u, (D.pr = u ∨ x = u) → D'.rowLinkAdj u a b ∧ D'.rowLinkAdj u b a := by
    intro u hu
    have h : D'.x s1 = u ∨ D'.y s1 = u := by rw [e1, e2]; exact hu
    exact ⟨⟨s1, h, Or.inl ⟨e3, e4⟩⟩, ⟨s1, h, Or.inr ⟨e3, e4⟩⟩⟩
  have r2 : ∀ u, (x = u ∨ y = u) → D'.rowLinkAdj u t b ∧ D'.rowLinkAdj u b t := by
    intro u hu
    have h : D'.x s2 = u ∨ D'.y s2 = u := by rw [f1, f2]; exact hu
    exact ⟨⟨s2, h, Or.inl ⟨f3, f4⟩⟩, ⟨s2, h, Or.inr ⟨f3, f4⟩⟩⟩
  have k1 : ∀ v, (a = v ∨ b = v) → D'.colLinkAdj v D.pr x ∧ D'.colLinkAdj v x D.pr := by
    intro v hv
    have h : D'.a s1 = v ∨ D'.b s1 = v := by rw [e3, e4]; exact hv
    exact ⟨⟨s1, h, Or.inl ⟨e1, e2⟩⟩, ⟨s1, h, Or.inr ⟨e1, e2⟩⟩⟩
  have k2 : ∀ v, (t = v ∨ b = v) → D'.colLinkAdj v x y ∧ D'.colLinkAdj v y x := by
    intro v hv
    have h : D'.a s2 = v ∨ D'.b s2 = v := by rw [f3, f4]; exact hv
    exact ⟨⟨s2, h, Or.inl ⟨f1, f2⟩⟩, ⟨s2, h, Or.inr ⟨f1, f2⟩⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact keep _ _ hD.pin_corner (fun h => htc h.2.symm)
  · intro s
    change D'.corner (D'.x s) (D'.a s) = true ∧ D'.corner (D'.x s) (D'.b s) = true ∧
      D'.corner (D'.y s) (D'.a s) = true ∧ D'.corner (D'.y s) (D'.b s) = true
    by_cases hs1 : s = s1
    · subst hs1
      rw [e1, e2, e3, e4]
      exact ⟨npa, npb, nxa, nxb⟩
    by_cases hs2 : s = s2
    · subst hs2
      rw [f1, f2, f3, f4]
      exact ⟨nxt, nxb, nyt, nyb⟩
    obtain ⟨o1, o2, o3, o4⟩ := LC_other D s1 s2 x y a t b s hs1 hs2
    obtain ⟨n1, n2, n3, n4⟩ := hrest s hs1 hs2
    obtain ⟨d1, d2, d3, d4⟩ := hD.sq_corners s
    rw [o1, o2, o3, o4]
    exact ⟨keep _ _ d1 n1, keep _ _ d2 n2, keep _ _ d3 n3, keep _ _ d4 n4⟩
  · intro p q
    have hf : ∀ p q, D.cornerAdj p q → Relation.ReflTransGen D'.cornerAdj p q := by
      intro p q h
      have hs : ∀ p q, D'.cornerAdj p q → D'.cornerAdj q p := by
        intro p q h
        rcases p with u | v <;> rcases q with u' | v' <;> exact h
      have path : Relation.ReflTransGen D'.cornerAdj (Sum.inl D.pr) (Sum.inr t) :=
        ((Relation.ReflTransGen.single (show D'.cornerAdj (Sum.inl D.pr) (Sum.inr a) from npa)).tail
          (show D'.cornerAdj (Sum.inr a) (Sum.inl x) from nxa)).tail
          (show D'.cornerAdj (Sum.inl x) (Sum.inr t) from nxt)
      have main : ∀ u v, D.corner u v = true →
          Relation.ReflTransGen D'.cornerAdj (Sum.inl u) (Sum.inr v) := by
        intro u v huv
        by_cases hc : u = D.pr ∧ v = t
        · rw [hc.1, hc.2]
          exact path
        · exact .single (keep u v huv hc)
      rcases p with u | v <;> rcases q with u' | v'
      · exact h.elim
      · exact main u v' h
      · exact E_rtg_symm hs (main u' v h)
      · exact h.elim
    exact E_rtg_map id hf (hD.corner_conn p q)
  · intro u p q hp hq
    change D'.corner u p = true at hp
    change D'.corner u q = true at hq
    change Relation.ReflTransGen (D'.rowLinkAdj u) p q
    have hs : ∀ p q, D'.rowLinkAdj u p q → D'.rowLinkAdj u q p := by
      rintro p q ⟨s, hsu, h⟩
      exact ⟨s, hsu, h.symm⟩
    have old : ∀ s, s ≠ s1 → s ≠ s2 → (D.x s = u ∨ D.y s = u) → ∀ p q,
        ((D.a s = p ∧ D.b s = q) ∨ (D.a s = q ∧ D.b s = p)) → D'.rowLinkAdj u p q := by
      intro s h1 h2 hsu p q h
      obtain ⟨o1, o2, o3, o4⟩ := LC_other D s1 s2 x y a t b s h1 h2
      refine ⟨s, ?_, ?_⟩
      · rw [o1, o2]
        exact hsu
      · rw [o3, o4]
        exact h
    by_cases hu : u = D.pr
    · subst hu
      let g : κ → κ := fun v => if v = t then a else v
      have gt : g t = a := by simp [g]
      have gne : ∀ v, v ≠ t → g v = v := fun v hv => by simp [g, hv]
      have hf : ∀ v w, D.rowLinkAdj D.pr v w →
          Relation.ReflTransGen (D'.rowLinkAdj D.pr) (g v) (g w) := by
        rintro v w ⟨s, hsu, h⟩
        by_cases hs1 : s = s1
        · subst hs1
          rw [ha1, hb1] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2, gt, gne a hat]
          · rw [← h1, ← h2, gt, gne a hat]
        by_cases hs2 : s = s2
        · subst hs2
          rw [ha2, hb2] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2, gt, gne b hbt]
            exact .single (r1 _ (Or.inl rfl)).1
          · rw [← h1, ← h2, gt, gne b hbt]
            exact .single (r1 _ (Or.inl rfl)).2
        obtain ⟨n1, n2, n3, n4⟩ := hrest s hs1 hs2
        have ha : D.a s ≠ t := fun e => hsu.elim (fun h => n1 ⟨h, e⟩) (fun h => n3 ⟨h, e⟩)
        have hb : D.b s ≠ t := fun e => hsu.elim (fun h => n2 ⟨h, e⟩) (fun h => n4 ⟨h, e⟩)
        have hv : v ≠ t := by
          rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
          · rw [← h1]; exact ha
          · rw [← h2]; exact hb
        have hw : w ≠ t := by
          rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
          · rw [← h2]; exact hb
          · rw [← h1]; exact ha
        rw [gne v hv, gne w hw]
        exact .single (old s hs1 hs2 hsu v w h)
      have key : ∀ v, D'.corner D.pr v = true → D.corner D.pr v = true ∧ v ≠ t := by
        intro v hv
        rcases (LC_corner D s1 s2 x y a t b D.pr v).1 hv with ⟨h, hn⟩ | ⟨h, -⟩
        · exact ⟨h, fun e => hn ⟨rfl, e⟩⟩
        · exact absurd h.symm hxp
      obtain ⟨cp, np⟩ := key p hp
      obtain ⟨cq, nq⟩ := key q hq
      have h := E_rtg_map g hf (hD.row_link_conn D.pr p q cp cq)
      rwa [gne p np, gne q nq] at h
    · have hf : ∀ v w, D.rowLinkAdj u v w → Relation.ReflTransGen (D'.rowLinkAdj u) v w := by
        rintro v w ⟨s, hsu, h⟩
        by_cases hs1 : s = s1
        · subst hs1
          rw [hx1, hy1] at hsu
          have hxu : x = u := hsu.resolve_left (fun e => hu e.symm)
          rw [ha1, hb1] at h
          have path : Relation.ReflTransGen (D'.rowLinkAdj u) a t :=
            (Relation.ReflTransGen.single (r1 u (Or.inr hxu)).1).tail (r2 u (Or.inl hxu)).2
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]
            exact path
          · rw [← h1, ← h2]
            exact E_rtg_symm hs path
        by_cases hs2 : s = s2
        · subst hs2
          rw [hx2, hy2] at hsu
          have hyu : y = u := hsu.resolve_left (fun e => hu e.symm)
          rw [ha2, hb2] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]
            exact .single (r2 u (Or.inr hyu)).1
          · rw [← h1, ← h2]
            exact .single (r2 u (Or.inr hyu)).2
        exact .single (old s hs1 hs2 hsu v w h)
      have down : ∀ v, D'.corner u v = true →
          ∃ v0, D.corner u v0 = true ∧ Relation.ReflTransGen (D'.rowLinkAdj u) v v0 := by
        intro v hv
        rcases (LC_corner D s1 s2 x y a t b u v).1 hv with ⟨h, -⟩ | ⟨h1, h2⟩
        · exact ⟨v, h, .refl⟩
        · refine ⟨a, by rw [h1]; exact cxa, ?_⟩
          rw [h2]
          exact .single (r1 u (Or.inr h1.symm)).2
      obtain ⟨p0, cp, pp⟩ := down p hp
      obtain ⟨q0, cq, qq⟩ := down q hq
      exact pp.trans ((E_rtg_map id hf (hD.row_link_conn u p0 q0 cp cq)).trans (E_rtg_symm hs qq))
  · intro v u w hu hw
    change D'.corner u v = true at hu
    change D'.corner w v = true at hw
    change Relation.ReflTransGen (D'.colLinkAdj v) u w
    have hs : ∀ p q, D'.colLinkAdj v p q → D'.colLinkAdj v q p := by
      rintro p q ⟨s, hsv, h⟩
      exact ⟨s, hsv, h.symm⟩
    have old : ∀ s, s ≠ s1 → s ≠ s2 → (D.a s = v ∨ D.b s = v) → ∀ p q,
        ((D.x s = p ∧ D.y s = q) ∨ (D.x s = q ∧ D.y s = p)) → D'.colLinkAdj v p q := by
      intro s h1 h2 hsv p q h
      obtain ⟨o1, o2, o3, o4⟩ := LC_other D s1 s2 x y a t b s h1 h2
      refine ⟨s, ?_, ?_⟩
      · rw [o3, o4]
        exact hsv
      · rw [o1, o2]
        exact h
    by_cases hv : v = t
    · subst hv
      let g : ρ → ρ := fun z => if z = D.pr then x else z
      have gp : g D.pr = x := by simp [g]
      have gne : ∀ z, z ≠ D.pr → g z = z := fun z hz => by simp [g, hz]
      have hf : ∀ p q, D.colLinkAdj v p q →
          Relation.ReflTransGen (D'.colLinkAdj v) (g p) (g q) := by
        rintro p q ⟨s, hsv, h⟩
        by_cases hs1 : s = s1
        · subst hs1
          rw [hx1, hy1] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2, gp, gne x hxp]
          · rw [← h1, ← h2, gp, gne x hxp]
        by_cases hs2 : s = s2
        · subst hs2
          rw [hx2, hy2] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2, gp, gne y hyp]
            exact .single (k2 _ (Or.inl rfl)).1
          · rw [← h1, ← h2, gp, gne y hyp]
            exact .single (k2 _ (Or.inl rfl)).2
        obtain ⟨n1, n2, n3, n4⟩ := hrest s hs1 hs2
        have hx' : D.x s ≠ D.pr := fun e => hsv.elim (fun h => n1 ⟨e, h⟩) (fun h => n2 ⟨e, h⟩)
        have hy' : D.y s ≠ D.pr := fun e => hsv.elim (fun h => n3 ⟨e, h⟩) (fun h => n4 ⟨e, h⟩)
        have hp' : p ≠ D.pr := by
          rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
          · rw [← h1]; exact hx'
          · rw [← h2]; exact hy'
        have hq' : q ≠ D.pr := by
          rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
          · rw [← h2]; exact hy'
          · rw [← h1]; exact hx'
        rw [gne p hp', gne q hq']
        exact .single (old s hs1 hs2 hsv p q h)
      have key : ∀ z, D'.corner z v = true → D.corner z v = true ∧ z ≠ D.pr := by
        intro z hz
        rcases (LC_corner D s1 s2 x y a v b z v).1 hz with ⟨h, hn⟩ | ⟨-, h⟩
        · exact ⟨h, fun e => hn ⟨e, rfl⟩⟩
        · exact absurd h.symm hbt
      obtain ⟨cu, nu⟩ := key u hu
      obtain ⟨cw, nw⟩ := key w hw
      have h := E_rtg_map g hf (hD.col_link_conn v u w cu cw)
      rwa [gne u nu, gne w nw] at h
    · have hf : ∀ p q, D.colLinkAdj v p q → Relation.ReflTransGen (D'.colLinkAdj v) p q := by
        rintro p q ⟨s, hsv, h⟩
        by_cases hs1 : s = s1
        · subst hs1
          rw [ha1, hb1] at hsv
          have hav : a = v := hsv.resolve_right (fun e => hv e.symm)
          rw [hx1, hy1] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]
            exact .single (k1 v (Or.inl hav)).1
          · rw [← h1, ← h2]
            exact .single (k1 v (Or.inl hav)).2
        by_cases hs2 : s = s2
        · subst hs2
          rw [ha2, hb2] at hsv
          have hbv : b = v := hsv.resolve_left (fun e => hv e.symm)
          rw [hx2, hy2] at h
          have path : Relation.ReflTransGen (D'.colLinkAdj v) D.pr y :=
            (Relation.ReflTransGen.single (k1 v (Or.inr hbv)).1).tail (k2 v (Or.inr hbv)).1
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]
            exact path
          · rw [← h1, ← h2]
            exact E_rtg_symm hs path
        exact .single (old s hs1 hs2 hsv p q h)
      have down : ∀ z, D'.corner z v = true →
          ∃ z0, D.corner z0 v = true ∧ Relation.ReflTransGen (D'.colLinkAdj v) z z0 := by
        intro z hz
        rcases (LC_corner D s1 s2 x y a t b z v).1 hz with ⟨h, -⟩ | ⟨h1, h2⟩
        · exact ⟨z, h, .refl⟩
        · refine ⟨D.pr, by rw [h2]; exact cpb, ?_⟩
          rw [h1]
          exact .single (k1 v (Or.inr h2.symm)).2
      obtain ⟨u0, cu, uu⟩ := down u hu
      obtain ⟨w0, cw, ww⟩ := down w hw
      exact uu.trans ((E_rtg_map id hf (hD.col_link_conn v u0 w0 cu cw)).trans (E_rtg_symm hs ww))

/-- The local change lowers the occurrence count at pr by one. -/
theorem GDiagram.occ_localChange {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (s1 s2 : ι) (x y : ρ) (a t b : κ) (hs12 : s1 ≠ s2)
    (hx1 : D.x s1 = D.pr) (hy1 : D.y s1 = x) (ha1 : D.a s1 = a) (hb1 : D.b s1 = t)
    (hx2 : D.x s2 = D.pr) (hy2 : D.y s2 = y) (ha2 : D.a s2 = t) (hb2 : D.b s2 = b)
    (hxp : x ≠ D.pr) (hyp : y ≠ D.pr) (htc : t ≠ D.pc) (hat : a ≠ t) (hbt : b ≠ t)
    (huses : D.uses D.pr t = 2) :
    (D.localChange s1 s2 x y a t b).occ D.pr + 1 = D.occ D.pr := by
  have _ := htc
  have _ := hat
  have _ := hbt
  have _ := huses
  change (∑ s, LC_o (D.localChange s1 s2 x y a t b) D.pr s) + 1 = ∑ s, LC_o D D.pr s
  rw [LC_sum_two s1 s2 hs12, LC_sum_two s1 s2 hs12 (LC_o D D.pr)]
  have hrest : ∑ s ∈ (Finset.univ.erase s1).erase s2,
        LC_o (D.localChange s1 s2 x y a t b) D.pr s
      = ∑ s ∈ (Finset.univ.erase s1).erase s2, LC_o D D.pr s := by
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨h1, h2⟩ := LC_mem_rest hs
    obtain ⟨e1, e2, -, -⟩ := LC_other D s1 s2 x y a t b s h1 h2
    unfold LC_o
    rw [e1, e2]
  obtain ⟨e1, e2, -, -⟩ := LC_s1 D s1 s2 x y a t b
  obtain ⟨f1, f2, -, -⟩ := LC_s2 D s1 s2 x y a t b hs12
  have n1 : LC_o (D.localChange s1 s2 x y a t b) D.pr s1 = 1 := by
    unfold LC_o
    rw [e1, e2]
    simp [hxp]
  have n2 : LC_o (D.localChange s1 s2 x y a t b) D.pr s2 = 0 := by
    unfold LC_o
    rw [f1, f2]
    simp [hxp, hyp]
  have o1 : LC_o D D.pr s1 = 1 := by
    unfold LC_o
    rw [hx1, hy1]
    simp [hxp]
  have o2 : LC_o D D.pr s2 = 1 := by
    unfold LC_o
    rw [hx2, hy2]
    simp [hyp]
  have _ := ha1
  have _ := hb1
  have _ := ha2
  have _ := hb2
  rw [hrest, n1, n2, o1, o2]
  omega

/-- The local change keeps the occurrence count at pc when b is not pc. -/
theorem GDiagram.occCol_localChange {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (s1 s2 : ι) (x y : ρ) (a t b : κ) (hs12 : s1 ≠ s2)
    (hx1 : D.x s1 = D.pr) (hy1 : D.y s1 = x) (ha1 : D.a s1 = a) (hb1 : D.b s1 = t)
    (hx2 : D.x s2 = D.pr) (hy2 : D.y s2 = y) (ha2 : D.a s2 = t) (hb2 : D.b s2 = b)
    (hxp : x ≠ D.pr) (hyp : y ≠ D.pr) (htc : t ≠ D.pc) (hat : a ≠ t) (hbt : b ≠ t)
    (huses : D.uses D.pr t = 2)
    (hbc : b ≠ D.pc) :
    (D.localChange s1 s2 x y a t b).occCol D.pc = D.occCol D.pc := by
  have _ := hxp
  have _ := hyp
  have _ := hat
  have _ := hbt
  have _ := huses
  have _ := hx1
  have _ := hy1
  have _ := hx2
  have _ := hy2
  change (∑ s, LC_oc (D.localChange s1 s2 x y a t b) D.pc s) = ∑ s, LC_oc D D.pc s
  rw [LC_sum_two s1 s2 hs12, LC_sum_two s1 s2 hs12 (LC_oc D D.pc)]
  have hrest : ∑ s ∈ (Finset.univ.erase s1).erase s2,
        LC_oc (D.localChange s1 s2 x y a t b) D.pc s
      = ∑ s ∈ (Finset.univ.erase s1).erase s2, LC_oc D D.pc s := by
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨h1, h2⟩ := LC_mem_rest hs
    obtain ⟨-, -, e3, e4⟩ := LC_other D s1 s2 x y a t b s h1 h2
    unfold LC_oc
    rw [e3, e4]
  obtain ⟨-, -, e3, e4⟩ := LC_s1 D s1 s2 x y a t b
  obtain ⟨-, -, f3, f4⟩ := LC_s2 D s1 s2 x y a t b hs12
  have n1 : LC_oc (D.localChange s1 s2 x y a t b) D.pc s1 = LC_oc D D.pc s1 := by
    unfold LC_oc
    rw [e3, e4, ha1, hb1]
    simp [htc, hbc]
  have n2 : LC_oc (D.localChange s1 s2 x y a t b) D.pc s2 = LC_oc D D.pc s2 := by
    unfold LC_oc
    rw [f3, f4, ha2, hb2]
  rw [hrest, n1, n2]

/-- Leaf deletion averages over the label of the new pin row. -/
theorem GDiagram.eval_leafDelete {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (s1 : ι) (x : ρ) (hx : x ≠ D.pr)
    (honly : ∀ s, s ≠ s1 → D.x s ≠ D.pr ∧ D.y s ≠ D.pr)
    (hs1x : D.x s1 = D.pr) (hs1y : D.y s1 = x) (hs1a : D.a s1 = D.pc) (hs1b : D.b s1 = D.pc)
    (M : SignHadamard n) (i j : Fin n) :
    D.eval M i j = (∑ x', (D.leafDelete s1 x hx honly).eval M x' j) / n := by
  have _ := hs1x
  have _ := hs1y
  let P : ({u : ρ // u ≠ D.pr} → Fin n) → (κ → Fin n) → ℝ := fun r τ =>
    ∏ s : {s : ι // s ≠ s1}, squareSign M (r ((D.leafDelete s1 x hx honly).x s))
      (r ((D.leafDelete s1 x hx honly).y s)) (τ ((D.leafDelete s1 x hx honly).a s))
      (τ ((D.leafDelete s1 x hx honly).b s))
  have hsq : ∀ (u : Fin n) (v : Fin n), M.H u v * M.H u v = 1 := by
    intro u v
    rcases M.sign u v with h | h <;> rw [h] <;> norm_num
  have h1 : ∀ u v : Fin n, ∀ w : Fin n, squareSign M u v w w = 1 := by
    intro u v w
    have e : squareSign M u v w w = (M.H u w * M.H u w) * (M.H v w * M.H v w) := by
      unfold squareSign
      ring
    rw [e, hsq, hsq, mul_one]
  have hP : ∀ t r (τ : κ → Fin n),
      ∏ s, squareSign M (E_ext D.pr t r (D.x s)) (E_ext D.pr t r (D.y s)) (τ (D.a s)) (τ (D.b s))
        = P r τ := by
    intro t r τ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s1), hs1a, hs1b, h1, one_mul,
      Finset.prod_subtype (Finset.univ.erase s1) (p := fun s => s ≠ s1) (by simp)]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [E_ext_ne D.pr t r (honly s.1 s.2).1, E_ext_ne D.pr t r (honly s.1 s.2).2]
    rfl
  have hnum : (∑ σ : ρ → Fin n, ∑ τ : κ → Fin n,
        if σ D.pr = i ∧ τ D.pc = j then
          ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0)
      = ∑ r : {u : ρ // u ≠ D.pr} → Fin n, ∑ τ : κ → Fin n, if τ D.pc = j then P r τ else 0 := by
    rw [E_sum_split D.pr]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [E_ext_self, hP, ite_and]
  have hsum : (∑ x' : Fin n, ∑ r : {u : ρ // u ≠ D.pr} → Fin n, ∑ τ : κ → Fin n,
        if r (D.leafDelete s1 x hx honly).pr = x' ∧ τ (D.leafDelete s1 x hx honly).pc = j
          then P r τ else 0)
      = ∑ r : {u : ρ // u ≠ D.pr} → Fin n, ∑ τ : κ → Fin n, if τ D.pc = j then P r τ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    change _ = if τ (D.leafDelete s1 x hx honly).pc = j then P r τ else 0
    simp [ite_and]
  have hcard : Fintype.card {s : ι // s ≠ s1} + 1 = Fintype.card ι := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe s1)
    rwa [Fintype.card_option] at h
  unfold GDiagram.eval
  rw [← Finset.sum_div, hnum]
  change _ = (∑ x' : Fin n, ∑ r : {u : ρ // u ≠ D.pr} → Fin n, ∑ τ : κ → Fin n,
      if r (D.leafDelete s1 x hx honly).pr = x' ∧ τ (D.leafDelete s1 x hx honly).pc = j
        then P r τ else 0) / (n : ℝ) ^ Fintype.card {s : ι // s ≠ s1} / n
  rw [hsum, ← hcard, pow_succ, div_div]

/-- Leaf deletion preserves admissibility. -/
theorem GDiagram.admissible_leafDelete {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (s1 : ι) (x : ρ) (hx : x ≠ D.pr)
    (honly : ∀ s, s ≠ s1 → D.x s ≠ D.pr ∧ D.y s ≠ D.pr)
    (hs1x : D.x s1 = D.pr) (hs1y : D.y s1 = x) (hs1a : D.a s1 = D.pc) (hs1b : D.b s1 = D.pc)
    (hD : D.Admissible) :
    (D.leafDelete s1 x hx honly).Admissible := by
  have hpr : ∀ v, D.corner D.pr v = true → v = D.pc := by
    intro v hv
    rcases (hD.row_link_conn D.pr v D.pc hv hD.pin_corner).cases_head with h | ⟨c, ⟨s, hs, h⟩, -⟩
    · exact h
    · have e : s = s1 := by
        by_contra hne
        exact hs.elim (honly s hne).1 (honly s hne).2
      subst e
      rw [hs1a, hs1b] at h
      rcases h with ⟨e1, -⟩ | ⟨-, e2⟩
      · exact e1.symm
      · exact e2.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := (hD.sq_corners s1).2.2.1
    rwa [hs1y, hs1a] at h
  · intro s
    exact hD.sq_corners s.1
  · intro p q
    let g : ρ ⊕ κ → {u : ρ // u ≠ D.pr} ⊕ κ := fun z =>
      match z with
      | Sum.inl u => if h : u = D.pr then Sum.inr D.pc else Sum.inl ⟨u, h⟩
      | Sum.inr v => Sum.inr v
    have hf : ∀ p q, D.cornerAdj p q →
        Relation.ReflTransGen (D.leafDelete s1 x hx honly).cornerAdj (g p) (g q) := by
      intro p q h
      rcases p with u | v <;> rcases q with u' | v'
      · exact h.elim
      · by_cases hu : u = D.pr
        · subst hu
          have e : v' = D.pc := hpr v' h
          simp only [g, ↓reduceDIte, e]
          exact .refl
        · simp only [g, hu, ↓reduceDIte]
          exact .single h
      · by_cases hu : u' = D.pr
        · subst hu
          have e : v = D.pc := hpr v h
          simp only [g, ↓reduceDIte, e]
          exact .refl
        · simp only [g, hu, ↓reduceDIte]
          exact .single h
      · exact h.elim
    have hg : ∀ p : {u : ρ // u ≠ D.pr} ⊕ κ, g (Sum.map Subtype.val id p) = p := by
      intro p
      rcases p with u | v
      · simp [g, u.2]
      · rfl
    have h := E_rtg_map g hf
      (hD.corner_conn (Sum.map Subtype.val id p) (Sum.map Subtype.val id q))
    rwa [hg, hg] at h
  · intro u p q hp hq
    have hf : ∀ a b, D.rowLinkAdj u.1 a b →
        Relation.ReflTransGen ((D.leafDelete s1 x hx honly).rowLinkAdj u) a b := by
      rintro a b ⟨s, hsu, h⟩
      by_cases hs : s = s1
      · subst hs
        rw [hs1a, hs1b] at h
        have e : a = b := by
          rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact e1.symm.trans e2
          · exact e2.symm.trans e1
        rw [e]
      · refine .single ⟨⟨s, hs⟩, ?_, h⟩
        exact hsu.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)
    exact E_rtg_map id hf (hD.row_link_conn u.1 p q hp hq)
  · intro v u w hu hw
    let g : ρ → {u : ρ // u ≠ D.pr} := fun z => if h : z = D.pr then ⟨x, hx⟩ else ⟨z, h⟩
    have gval : ∀ z : {u : ρ // u ≠ D.pr}, g z.1 = z := fun z => by simp [g, z.2]
    have hf : ∀ a b, D.colLinkAdj v a b →
        Relation.ReflTransGen ((D.leafDelete s1 x hx honly).colLinkAdj v) (g a) (g b) := by
      rintro a b ⟨s, hsv, h⟩
      by_cases hs : s = s1
      · subst hs
        rw [hs1x, hs1y] at h
        have gp : g D.pr = ⟨x, hx⟩ := by simp [g]
        have gx : g x = ⟨x, hx⟩ := gval ⟨x, hx⟩
        have e : g a = g b := by
          rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [← e1, ← e2, gp, gx]
          · rw [← e1, ← e2, gp, gx]
        rw [e]
      · have ga : g (D.x s) = (D.leafDelete s1 x hx honly).x ⟨s, hs⟩ :=
          gval ((D.leafDelete s1 x hx honly).x ⟨s, hs⟩)
        have gb : g (D.y s) = (D.leafDelete s1 x hx honly).y ⟨s, hs⟩ :=
          gval ((D.leafDelete s1 x hx honly).y ⟨s, hs⟩)
        refine .single ⟨⟨s, hs⟩, hsv, ?_⟩
        rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl ⟨by rw [← e1]; exact ga.symm, by rw [← e2]; exact gb.symm⟩
        · exact Or.inr ⟨by rw [← e1]; exact ga.symm, by rw [← e2]; exact gb.symm⟩
    have h := E_rtg_map g hf (hD.col_link_conn v u.1 w.1 hu hw)
    rwa [gval, gval] at h


end
end HadamardRecovery
end
