module

public import Mathlib
public import HadamardRecovery.SqDefs
public import HadamardRecovery.LocalChange
public import HadamardRecovery.Balanced
public import HadamardRecovery.BridgeCut
public import HadamardRecovery.GDiagramBasic
public import HadamardRecovery.Reductions
public import HadamardRecovery.Uniform
public import HadamardRecovery.Matrix

/-! The induction behind Proposition 1: the squared statement, its transfers, and the cases. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

/-- The squared half of Proposition 1 for one diagram. -/
def MAIN_P {ρ κ ι : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι) : Prop :=
  ∃ a : ℝ, (a = 0 ∨ a = 1) ∧ ∃ C : ℝ, ∀ (n : ℕ) (M : SignHadamard n),
    ∑ i, ∑ j, (D.eval M i j - a) ^ 2 ≤ C * Real.sqrt n

/-- The induction hypothesis: all diagrams below (N, k, m) in the lexicographic order. -/
def MAIN_Rec (N k m : ℕ) : Prop :=
  ∀ (ρ κ ι : Type) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι), D.Admissible →
    (Fintype.card ι < N ∨ (Fintype.card ι ≤ N ∧ Fintype.card ρ + Fintype.card κ < k) ∨
      (Fintype.card ι ≤ N ∧ Fintype.card ρ + Fintype.card κ ≤ k ∧
        D.occ D.pr + D.occCol D.pc < m)) → MAIN_P D

/-- Transfer along equality of values. -/
lemma MAIN_of_eq {ρ κ ι ρ' κ' ι' : Type}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] [DecidableEq κ'] [Fintype ι'] [DecidableEq ι']
    {D' : GDiagram ρ' κ' ι'} {D : GDiagram ρ κ ι}
    (h : ∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n), D'.eval M i j = D.eval M i j)
    (hP : MAIN_P D') : MAIN_P D := by
  obtain ⟨a, ha, C, hC⟩ := hP
  refine ⟨a, ha, C, fun n M => ?_⟩
  simp only [← h n M]
  exact hC n M

/-- Transfer from the transposed diagram. -/
lemma MAIN_of_transpose {ρ κ ι : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι) (hP : MAIN_P D.transpose) : MAIN_P D := by
  obtain ⟨a, ha, C, hC⟩ := hP
  refine ⟨a, ha, C, fun n M => ?_⟩
  have h := hC n M.transpose
  rw [Finset.sum_comm] at h
  simpa only [GDiagram.eval_transpose] using h

/-- A squared bound gives the statement with limit 0. -/
lemma MAIN_of_bound {ρ κ ι : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι)
    (h : ∀ (n : ℕ) (M : SignHadamard n), ∑ i, ∑ j, (D.eval M i j) ^ 2 ≤ Real.sqrt n) :
    MAIN_P D :=
  ⟨0, Or.inl rfl, 1, fun n M => by simpa only [sub_zero, one_mul] using h n M⟩

/-- Only the pin vertices. -/
lemma MAIN_pins {ρ κ ι : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι)
    (hr : ∀ u, u = D.pr) (hc : ∀ v, v = D.pc) : MAIN_P D := by
  by_cases hk : Fintype.card ι = 0
  · refine ⟨1, Or.inr rfl, 0, fun n M => ?_⟩
    have h : ∀ i j : Fin n, D.eval M i j - 1 = 0 := by
      intro i j
      have hn : 0 < n := by
        have := i.isLt
        omega
      rw [D.eval_pins_only hr hc hn M i j, hk]
      simp
    simp [h]
  · refine ⟨0, Or.inl rfl, 1, fun n M => ?_⟩
    rw [one_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos h1n).ne'
    have h1 : ∀ i j : Fin n, (D.eval M i j - 0) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
      intro i j
      rw [D.eval_pins_only hr hc hn M i j, sub_zero, div_pow, one_pow, ← pow_mul]
      exact one_div_le_one_div_of_le (pow_pos (lt_of_lt_of_le one_pos h1n) 2)
        (pow_le_pow_right₀ h1n (by omega))
    calc ∑ i, ∑ j, (D.eval M i j - 0) ^ 2 ≤ ∑ _i : Fin n, ∑ _j : Fin n, 1 / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
      _ = 1 := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← pow_two, mul_one_div,
            div_self (pow_ne_zero 2 hn0)]
      _ ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact h1n)

/-- The bridge cut case. -/
lemma MAIN_bridge {ρ κ ι : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι)
    (hD : D.Admissible) (s0 : ι) (x : ρ) (y : κ)
    (hs0 : D.x s0 = D.pr ∧ D.y s0 = x ∧ D.a s0 = D.pc ∧ D.b s0 = y)
    (hx : x ≠ D.pr) (hy : y ≠ D.pc)
    (hbr : ¬ Relation.ReflTransGen (D.rowAdjExcept s0) D.pr x)
    (hbc : ¬ Relation.ReflTransGen (D.transpose.rowAdjExcept s0) D.pc y)
    (ih : ∀ (ρ' κ' ι' : Type) [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] [DecidableEq κ']
      [Fintype ι'] [DecidableEq ι'] (D' : GDiagram ρ' κ' ι'), D'.Admissible →
      Fintype.card ι' < Fintype.card ι → MAIN_P D') : MAIN_P D := by
  obtain ⟨R00, R01, R10, R11, C00, C01, C10, C11, S00, S01, S10, S11, D00, D01, D10, D11,
    hA00, hA01, hA10, hA11, hcard, hev⟩ := D.bridge_cut hD s0 x y hs0 hx hy hbr hbc
  obtain ⟨a00, ha00, K00, hK00⟩ := ih _ _ _ D00 hA00 (by rw [Fintype.card_coe]; omega)
  obtain ⟨a01, ha01, K01, hK01⟩ := ih _ _ _ D01 hA01 (by rw [Fintype.card_coe]; omega)
  obtain ⟨a10, ha10, K10, hK10⟩ := ih _ _ _ D10 hA10 (by rw [Fintype.card_coe]; omega)
  obtain ⟨a11, ha11, K11, hK11⟩ := ih _ _ _ D11 hA11 (by rw [Fintype.card_coe]; omega)
  obtain ⟨K, hK, k00, k01, k10, k11⟩ : ∃ K : ℝ, 0 ≤ K ∧ K00 ≤ K ∧ K01 ≤ K ∧ K10 ≤ K ∧
      K11 ≤ K :=
    ⟨max (max (max K00 K01) (max K10 K11)) 0, le_max_right _ _,
      le_max_of_le_left (le_max_of_le_left (le_max_left _ _)),
      le_max_of_le_left (le_max_of_le_left (le_max_right _ _)),
      le_max_of_le_left (le_max_of_le_right (le_max_left _ _)),
      le_max_of_le_left (le_max_of_le_right (le_max_right _ _))⟩
  have hle : ∀ a : ℝ, a = 0 ∨ a = 1 → |a| ≤ 1 := by
    rintro a (rfl | rfl) <;> simp
  have hmul : ∀ a b : ℝ, a = 0 ∨ a = 1 → b = 0 ∨ b = 1 → a * b = 0 ∨ a * b = 1 := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  refine ⟨a00 * a01 * a11 * a10, hmul _ _ (hmul _ _ (hmul _ _ ha00 ha01) ha11) ha10,
    50 * (K + K ^ 2 + K ^ 3), fun n M => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hmono : ∀ c : ℝ, c ≤ K → c * Real.sqrt n ≤ K * Real.sqrt n :=
    fun c h => mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
  have h := bridge_compose M hn K hK (fun i j => D00.eval M i j) (fun i j => D01.eval M i j)
    (fun i j => D10.eval M i j) (fun i j => D11.eval M i j) a00 a01 a10 a11
    (hle _ ha00) (hle _ ha01) (hle _ ha10) (hle _ ha11)
    (fun i j => D00.uniform hA00 M i j)
    ((hK00 n M).trans (hmono _ k00)) ((hK01 n M).trans (hmono _ k01))
    ((hK10 n M).trans (hmono _ k10)) ((hK11 n M).trans (hmono _ k11))
  simp only [hev n M]
  exact h

/-- Balanced case: either the statement follows, or every square at pr is a row bridge. -/
lemma MAIN_step {ρ κ ι : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι)
    (hD : D.Admissible) (hred : D.Reduced)
    (hr : 1 ≤ Fintype.card {u : ρ // u ≠ D.pr})
    (hrc : Fintype.card {v : κ // v ≠ D.pc} = Fintype.card {u : ρ // u ≠ D.pr})
    (N k m : ℕ) (hN : Fintype.card ι ≤ N) (hk : Fintype.card ρ + Fintype.card κ ≤ k)
    (hm : D.occ D.pr + D.occCol D.pc ≤ m) (ih : MAIN_Rec N k m) :
    MAIN_P D ∨ D.RowBridgeAt := by
  rcases D.balanced_cases hD hred hr hrc with ⟨Γ, hΓ, ht⟩ | ⟨D', hD', _, _, _, he, hlt⟩ |
    ⟨D₁, s1, x, hx, honly, _, _, hL, heq⟩ | hb
  · exact Or.inl (MAIN_of_bound D fun n M => D.sq_bound_of_test hD hred hrc Γ hΓ ht M)
  · refine Or.inl (MAIN_of_eq he (ih _ _ _ D' hD' (Or.inr (Or.inr ⟨hN, hk, ?_⟩))))
    omega
  · have hcard : Fintype.card {s : ι // s ≠ s1} < Fintype.card ι :=
      Fintype.card_subtype_lt (p := fun s => s ≠ s1) (x := s1) (fun h => h rfl)
    obtain ⟨a, ha, C, hC⟩ := ih _ _ _ _ hL (Or.inl (lt_of_lt_of_le hcard hN))
    refine Or.inl ⟨a, ha, C, fun n M => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have h2 := avg_leaf hn (fun x' j => (D₁.leafDelete s1 x hx honly).eval M x' j) a
    simp only [heq n M]
    exact h2.trans (hC n M)
  · exact Or.inr hb

/-- Proposition 1, squared half, by lexicographic strong induction on the number of squares,
the number of vertices and the pin occurrence count. -/
lemma MAIN_aux : ∀ (N k m : ℕ) (ρ κ ι : Type) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [DecidableEq κ] [Fintype ι] [DecidableEq ι] (D : GDiagram ρ κ ι), D.Admissible →
    Fintype.card ι = N → Fintype.card ρ + Fintype.card κ = k →
    D.occ D.pr + D.occCol D.pc = m → MAIN_P D := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro ρ κ ι _ _ _ _ _ _ D hD hN hk hm
        have ih : MAIN_Rec N k m := by
          intro ρ' κ' ι' _ _ _ _ _ _ D' hD' h
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · exact ihN _ h _ _ ρ' κ' ι' D' hD' rfl rfl rfl
          · rcases lt_or_eq_of_le h1 with h1 | h1
            · exact ihN _ h1 _ _ ρ' κ' ι' D' hD' rfl rfl rfl
            · exact ihk _ h2 _ ρ' κ' ι' D' hD' h1 rfl rfl
          · rcases lt_or_eq_of_le h1 with h1 | h1
            · exact ihN _ h1 _ _ ρ' κ' ι' D' hD' rfl rfl rfl
            rcases lt_or_eq_of_le h2 with h2 | h2
            · exact ihk _ h2 _ ρ' κ' ι' D' hD' h1 rfl rfl
            exact ihm _ h3 ρ' κ' ι' D' hD' h1 h2 rfl
        have hDt := GDiagram.admissible_transpose D hD
        by_cases hrow : ∃ u, u ≠ D.pr ∧ (D.pdeg u = 2 ∨ D.pdeg u = 0)
        · obtain ⟨x, hx, h2 | h0⟩ := hrow
          · obtain ⟨a, b, hab, hb, hodd⟩ := U_pair D x h2
            have hlt : Fintype.card {v : κ // v ≠ b} < Fintype.card κ :=
              Fintype.card_subtype_lt (p := fun v => v ≠ b) (x := b) (fun h => h rfl)
            exact MAIN_of_eq
              (fun _ M i j => GDiagram.eval_avgRow D x hx a b hab hb hodd M i j)
              (ih _ _ _ (D.avgRow a b hab hb)
                (GDiagram.admissible_avgRow D x hx a b hab hb hodd hD)
                (Or.inr (Or.inl ⟨hN.le, by omega⟩)))
          · have hiso := U_iso D x h0
            obtain ⟨s0, y, hxy, hs0⟩ := GDiagram.exists_merge_square D hD x hx.symm
            have hlt : Fintype.card {s : ι // s ≠ s0} < Fintype.card ι :=
              Fintype.card_subtype_lt (p := fun s => s ≠ s0) (x := s0) (fun h => h rfl)
            exact MAIN_of_eq
              (fun _ M i j => GDiagram.eval_mergeRow D x y hxy hx.symm s0 hiso hs0 M i j)
              (ih _ _ _ (D.mergeRow x y hxy hx.symm s0)
                (GDiagram.admissible_mergeRow D x y hxy hx.symm s0 hiso hs0 hD)
                (Or.inl (by omega)))
        by_cases hcol : ∃ v, v ≠ D.pc ∧ (D.transpose.pdeg v = 2 ∨ D.transpose.pdeg v = 0)
        · obtain ⟨x, hx, h2 | h0⟩ := hcol
          · obtain ⟨a, b, hab, hb, hodd⟩ := U_pair D.transpose x h2
            have hlt : Fintype.card {u : ρ // u ≠ b} < Fintype.card ρ :=
              Fintype.card_subtype_lt (p := fun u => u ≠ b) (x := b) (fun h => h rfl)
            have he : ∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n),
                (D.transpose.avgRow a b hab hb).transpose.eval M i j = D.eval M i j :=
              fun _ M i j =>
                ((GDiagram.eval_transpose
                    (D.transpose.avgRow a b hab hb).transpose M i j).symm.trans
                  (GDiagram.eval_avgRow D.transpose x hx a b hab hb hodd M.transpose j i)).trans
                  (GDiagram.eval_transpose D M i j)
            exact MAIN_of_eq he
              (ih _ _ _ (D.transpose.avgRow a b hab hb).transpose
                (GDiagram.admissible_transpose _
                  (GDiagram.admissible_avgRow D.transpose x hx a b hab hb hodd hDt))
                (Or.inr (Or.inl ⟨hN.le, by omega⟩)))
          · have hiso := U_iso D.transpose x h0
            obtain ⟨s0, y, hxy, hs0⟩ := GDiagram.exists_merge_square D.transpose hDt x hx.symm
            have hlt : Fintype.card {s : ι // s ≠ s0} < Fintype.card ι :=
              Fintype.card_subtype_lt (p := fun s => s ≠ s0) (x := s0) (fun h => h rfl)
            have he : ∀ (n : ℕ) (M : SignHadamard n) (i j : Fin n),
                (D.transpose.mergeRow x y hxy hx.symm s0).transpose.eval M i j = D.eval M i j :=
              fun _ M i j =>
                ((GDiagram.eval_transpose
                    (D.transpose.mergeRow x y hxy hx.symm s0).transpose M i j).symm.trans
                  (GDiagram.eval_mergeRow D.transpose x y hxy hx.symm s0 hiso hs0
                    M.transpose j i)).trans
                  (GDiagram.eval_transpose D M i j)
            exact MAIN_of_eq he
              (ih _ _ _ (D.transpose.mergeRow x y hxy hx.symm s0).transpose
                (GDiagram.admissible_transpose _
                  (GDiagram.admissible_mergeRow D.transpose x y hxy hx.symm s0 hiso hs0 hDt))
                (Or.inl (by omega)))
        have hred1 : ∀ u, u ≠ D.pr → 4 ≤ D.pdeg u := by
          intro u hu
          have h2 : D.pdeg u ≠ 2 := fun h => hrow ⟨u, hu, Or.inl h⟩
          have h0 : D.pdeg u ≠ 0 := fun h => hrow ⟨u, hu, Or.inr h⟩
          obtain ⟨r, hr⟩ := GDiagram.pdeg_even D u
          omega
        have hred2 : ∀ v, v ≠ D.pc → 4 ≤ D.transpose.pdeg v := by
          intro v hv
          have h2 : D.transpose.pdeg v ≠ 2 := fun h => hcol ⟨v, hv, Or.inl h⟩
          have h0 : D.transpose.pdeg v ≠ 0 := fun h => hcol ⟨v, hv, Or.inr h⟩
          obtain ⟨r, hr⟩ := GDiagram.pdeg_even D.transpose v
          omega
        have hred : D.Reduced := ⟨hred1, hred2⟩
        have hredt : D.transpose.Reduced := ⟨hred2, hred1⟩
        by_cases hpins : (∀ u, u = D.pr) ∧ (∀ v, v = D.pc)
        · exact MAIN_pins D hpins.1 hpins.2
        rcases lt_trichotomy (Fintype.card {v : κ // v ≠ D.pc})
            (Fintype.card {u : ρ // u ≠ D.pr}) with hlt | hrc | hlt
        · exact MAIN_of_bound D fun n M => D.sq_bound_unbalanced hD hred hlt M
        swap
        · exact MAIN_of_transpose D
            (MAIN_of_bound D.transpose fun n M =>
              D.transpose.sq_bound_unbalanced hDt hredt hlt M)
        have hr : 1 ≤ Fintype.card {u : ρ // u ≠ D.pr} := by
          by_contra h0
          refine hpins ⟨fun u => ?_, fun v => ?_⟩
          · by_contra hu
            have : 0 < Fintype.card {u : ρ // u ≠ D.pr} := Fintype.card_pos_iff.2 ⟨⟨u, hu⟩⟩
            omega
          · by_contra hv
            have : 0 < Fintype.card {v : κ // v ≠ D.pc} := Fintype.card_pos_iff.2 ⟨⟨v, hv⟩⟩
            omega
        rcases MAIN_step D hD hred hr hrc N k m hN.le hk.le hm.le ih with h | hbr
        · exact h
        have hr' : 1 ≤ Fintype.card {v : κ // v ≠ D.pc} := by omega
        have hk' : Fintype.card κ + Fintype.card ρ ≤ k := by omega
        have hm' : D.occCol D.pc + D.occ D.pr ≤ m := by omega
        rcases MAIN_step D.transpose hDt hredt hr' hrc.symm N k m hN.le hk' hm' ih with h | hbc
        · exact MAIN_of_transpose D h
        obtain ⟨s0, sR, sC, x, y, h1, h2, h3, h4, hx, hy, hnr, hnc⟩ :=
          D.exists_cut_square hD hr hbr hbc
        refine MAIN_of_eq (fun _ M i j => D.eval_reorient s0 sR sC M i j) ?_
        refine MAIN_bridge (D.reorient s0 sR sC) ((D.admissible_reorient s0 sR sC).2 hD)
          s0 x y ⟨h1, h2, h3, h4⟩ hx hy hnr hnc ?_
        intro ρ' κ' ι' _ _ _ _ _ _ D' hD' h
        exact ih _ _ _ D' hD' (Or.inl (lt_of_lt_of_le h hN.le))

end
end HadamardRecovery
end
