module

public import Mathlib
public import HadamardRecovery.SqDefs
public import HadamardRecovery.LocalChange
public import HadamardRecovery.Matrix
public import HadamardRecovery.FHelpers
public import HadamardRecovery.CUTHelpers

/-! The cut square and the bridge cut into four children. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ}

/-- With only bridges at both pins, some square through pr and pc cuts rows and columns. -/
theorem GDiagram.exists_cut_square {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (hD : D.Admissible) (hr : 1 ≤ Fintype.card {u : ρ // u ≠ D.pr})
    (hbr : D.RowBridgeAt) (hbc : D.transpose.RowBridgeAt) :
    ∃ (s0 : ι) (swapR swapC : Bool) (x : ρ) (y : κ),
      let D' := D.reorient s0 swapR swapC
      D'.x s0 = D.pr ∧ D'.y s0 = x ∧ D'.a s0 = D.pc ∧ D'.b s0 = y ∧ x ≠ D.pr ∧ y ≠ D.pc ∧
      ¬ Relation.ReflTransGen (D'.rowAdjExcept s0) D.pr x ∧
      ¬ Relation.ReflTransGen (D'.transpose.rowAdjExcept s0) D.pc y := by
  have hpr : ∃ s, D.x s = D.pr ∨ D.y s = D.pr := by
    obtain ⟨⟨u, hu⟩⟩ := Fintype.card_pos_iff.1 hr
    obtain ⟨w, ⟨_, s, hs⟩, _⟩ := F_exists_closer D hD u D.pr hu.symm
    exact ⟨s, hs.imp And.left And.right⟩
  obtain ⟨s1, hs1⟩ := hpr
  have hq : ∃ q, q ≠ D.pc ∧ D.corner D.pr q = true := by
    have hab := (hbr s1 hs1).2.1
    obtain ⟨c1, c2, c3, c4⟩ := hD.sq_corners s1
    have h12 : D.corner D.pr (D.a s1) = true ∧ D.corner D.pr (D.b s1) = true := by
      rcases hs1 with e | e
      · rw [← e]; exact ⟨c1, c2⟩
      · rw [← e]; exact ⟨c3, c4⟩
    by_cases ha : D.a s1 = D.pc
    · exact ⟨D.b s1, fun e => hab (ha.trans e.symm), h12.2⟩
    · exact ⟨D.a s1, ha, h12.1⟩
  obtain ⟨q, hq, hqc⟩ := hq
  have hs0 : ∃ s, (D.x s = D.pr ∨ D.y s = D.pr) ∧ (D.a s = D.pc ∨ D.b s = D.pc) := by
    rcases (hD.row_link_conn D.pr D.pc q hD.pin_corner hqc).cases_head with e | ⟨z, hz, _⟩
    · exact absurd e.symm hq
    obtain ⟨s, hs, hab⟩ := hz
    exact ⟨s, hs, hab.imp And.left And.right⟩
  obtain ⟨s0, hrow, hcol⟩ := hs0
  obtain ⟨hxy, _, hnr⟩ := hbr s0 hrow
  obtain ⟨hab, _, hnc⟩ := hbc s0 hcol
  change D.a s0 ≠ D.b s0 at hab
  have hR : ∃ (swapR : Bool) (x : ρ),
      (D.reorient s0 swapR false).x s0 = D.pr ∧ (D.reorient s0 swapR false).y s0 = x ∧
      x ≠ D.pr ∧ ¬ Relation.ReflTransGen (D.rowAdjExcept s0) D.pr x := by
    rcases hrow with e | e
    · refine ⟨false, D.y s0, ?_, ?_, fun h => hxy (e.trans h.symm), e ▸ hnr⟩
      · simpa [GDiagram.reorient] using e
      · simp [GDiagram.reorient]
    · refine ⟨true, D.x s0, ?_, ?_, fun h => hxy (h.trans e.symm), fun h => hnr ?_⟩
      · simpa [GDiagram.reorient] using e
      · simp [GDiagram.reorient]
      rw [e]
      refine E_rtg_symm ?_ h
      rintro a b ⟨hne, s, hs, h⟩
      exact ⟨hne.symm, s, hs, h.symm⟩
  have hC : ∃ (swapC : Bool) (y : κ),
      (if swapC = true then D.b s0 else D.a s0) = D.pc ∧
      (if swapC = true then D.a s0 else D.b s0) = y ∧
      y ≠ D.pc ∧ ¬ Relation.ReflTransGen (D.transpose.rowAdjExcept s0) D.pc y := by
    rcases hcol with e | e
    · refine ⟨false, D.b s0, by simpa using e, by simp, fun h => hab (e.trans h.symm), ?_⟩
      rw [← e]; exact hnc
    · refine ⟨true, D.a s0, by simpa using e, by simp, fun h => hab (h.trans e.symm),
        fun h => hnc ?_⟩
      change Relation.ReflTransGen (D.transpose.rowAdjExcept s0) (D.a s0) (D.b s0)
      rw [e]
      refine E_rtg_symm ?_ h
      rintro a b ⟨hne, s, hs, h⟩
      exact ⟨hne.symm, s, hs, h.symm⟩
  obtain ⟨swapR, x, h1, h2, h3, h4⟩ := hR
  obtain ⟨swapC, y, k1, k2, k3, k4⟩ := hC
  have er : (D.reorient s0 swapR swapC).rowAdjExcept s0 = D.rowAdjExcept s0 := by
    funext u w
    refine propext (and_congr_right fun _ => exists_congr fun s => and_congr_right fun hs => ?_)
    simp [GDiagram.reorient, hs]
  have ec : (D.reorient s0 swapR swapC).transpose.rowAdjExcept s0
      = D.transpose.rowAdjExcept s0 := by
    funext u w
    refine propext (and_congr_right fun _ => exists_congr fun s => and_congr_right fun hs => ?_)
    simp [GDiagram.reorient, GDiagram.transpose, hs]
  refine ⟨s0, swapR, swapC, x, y, h1, h2, ?_, ?_, h3, k3, ?_, ?_⟩
  · simpa [GDiagram.reorient] using k1
  · simpa [GDiagram.reorient] using k2
  · rw [er]; exact h4
  · rw [ec]; exact k4

/-- Cutting at a square that bridges both sides factors the value through four children. -/
theorem GDiagram.bridge_cut {ρ κ ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι)
    (hD : D.Admissible) (s0 : ι) (x : ρ) (y : κ)
    (hs0 : D.x s0 = D.pr ∧ D.y s0 = x ∧ D.a s0 = D.pc ∧ D.b s0 = y)
    (hx : x ≠ D.pr) (hy : y ≠ D.pc)
    (hbr : ¬ Relation.ReflTransGen (D.rowAdjExcept s0) D.pr x)
    (hbc : ¬ Relation.ReflTransGen (D.transpose.rowAdjExcept s0) D.pc y) :
    ∃ (R00 R01 R10 R11 : Finset ρ) (C00 C01 C10 C11 : Finset κ) (S00 S01 S10 S11 : Finset ι)
      (D00 : GDiagram {u // u ∈ R00} {v // v ∈ C00} {s // s ∈ S00})
      (D01 : GDiagram {u // u ∈ R01} {v // v ∈ C01} {s // s ∈ S01})
      (D10 : GDiagram {u // u ∈ R10} {v // v ∈ C10} {s // s ∈ S10})
      (D11 : GDiagram {u // u ∈ R11} {v // v ∈ C11} {s // s ∈ S11}),
      D00.Admissible ∧ D01.Admissible ∧ D10.Admissible ∧ D11.Admissible ∧
      S00.card + S01.card + S10.card + S11.card + 1 = Fintype.card ι ∧
      ∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n),
        D.eval M i j = D00.eval M i j *
          gauge M (triple (gauge M (fun p q => D01.eval M p q))
            (gauge M (fun p q => D11.eval M p q))
            (gauge M (fun p q => D10.eval M p q))) i j := by
  have h : CUT_Data D s0 x y := ⟨hD, hs0.1, hs0.2.1, hs0.2.2.1, hs0.2.2.2, hx, hy, hbr, hbc⟩
  refine ⟨CUT_R D s0 x false false, CUT_R D s0 x false true, CUT_R D s0 x true false,
    CUT_R D s0 x true true,
    CUT_R D.transpose s0 y false false, CUT_R D.transpose s0 y true false,
    CUT_R D.transpose s0 y false true, CUT_R D.transpose s0 y true true,
    CUT_S D s0 false false, CUT_S D s0 false true, CUT_S D s0 true false, CUT_S D s0 true true,
    CUT_child h false false, CUT_child h false true, CUT_child h true false,
    CUT_child h true true,
    CUT_child_admissible h _ _, CUT_child_admissible h _ _, CUT_child_admissible h _ _,
    CUT_child_admissible h _ _, ?_, ?_⟩
  · have hfib := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.erase s0)
      (t := (Finset.univ : Finset (Bool × Bool)))
      (f := fun s => (CUT_side D s0 (D.x s), CUT_side D.transpose s0 (D.a s)))
      (fun _ _ => Finset.mem_univ _)
    have e : ∀ k : Bool × Bool, (Finset.univ.erase s0).filter
        (fun s => (CUT_side D s0 (D.x s), CUT_side D.transpose s0 (D.a s)) = k)
        = CUT_S D s0 k.1 k.2 := by
      intro k
      ext s
      simp [CUT_S, Prod.ext_iff]
    simp only [e, Fintype.sum_prod_type, Fintype.sum_bool] at hfib
    have := Finset.card_erase_add_one (Finset.mem_univ s0)
    rw [Finset.card_univ] at this
    omega
  · intro n M i j
    rw [CUT_identity h M i j, Finset.sum_comm]
    unfold gauge triple
    rw [mul_div_assoc', mul_div_assoc', Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, squareSign, Bool.cond_true,
      Bool.cond_false]
    ring


end
end HadamardRecovery
end
