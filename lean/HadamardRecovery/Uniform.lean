module

public import Mathlib
public import HadamardRecovery.Bounds
public import HadamardRecovery.GDiagramBasic
public import HadamardRecovery.Reductions
public import HadamardRecovery.Counting

/-! The uniform bound for every admissible diagram. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

universe u₁ u₂ u₃

variable {n : ℕ} {ρ κ ι : Type*}

/-- A row of parity degree 2 has two odd columns, the second of which is not the pin. -/
lemma U_pair [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (x : ρ) (h : D.pdeg x = 2) :
    ∃ a b : κ, a ≠ b ∧ b ≠ D.pc ∧ ∀ v, D.odd x v = true ↔ (v = a ∨ v = b) := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h
  have hodd : ∀ v, D.odd x v = true ↔ (v = a ∨ v = b) := by
    intro v
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using Finset.ext_iff.1 he v
  by_cases hb : b = D.pc
  · exact ⟨b, a, hab.symm, fun ha => hab (ha.trans hb.symm), fun v => (hodd v).trans or_comm⟩
  · exact ⟨a, b, hab, hb, hodd⟩

/-- A row of parity degree 0 has no odd column. -/
lemma U_iso [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (x : ρ) (h : D.pdeg x = 0) (v : κ) : D.odd x v = false := by
  have := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h) (Finset.mem_univ v)
  simpa using this

/-- The uniform bound, by strong induction on the total number of rows, columns and squares. -/
lemma U_aux (M : SignHadamard n) (i j : Fin n) :
    ∀ (m : ℕ) (ρ : Type u₁) (κ : Type u₂) (ι : Type u₃)
      [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
      (D : GDiagram ρ κ ι), D.Admissible →
      Fintype.card ρ + Fintype.card κ + Fintype.card ι = m → |D.eval M i j| ≤ 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ρ κ ι _ _ _ _ _ _ D hD hm
    have hDt := GDiagram.admissible_transpose D hD
    by_cases hrow : ∃ u, u ≠ D.pr ∧ (D.pdeg u = 2 ∨ D.pdeg u = 0)
    · obtain ⟨x, hx, h2 | h0⟩ := hrow
      · obtain ⟨a, b, hab, hb, hodd⟩ := U_pair D x h2
        have hlt : Fintype.card {v : κ // v ≠ b} < Fintype.card κ :=
          Fintype.card_subtype_lt (p := fun v => v ≠ b) (x := b) (fun h => h rfl)
        rw [← GDiagram.eval_avgRow D x hx a b hab hb hodd M i j]
        exact ih _ (by omega) _ _ _ (D.avgRow a b hab hb)
          (GDiagram.admissible_avgRow D x hx a b hab hb hodd hD) rfl
      · have hiso := U_iso D x h0
        obtain ⟨s0, y, hxy, hs0⟩ := GDiagram.exists_merge_square D hD x hx.symm
        have hlt : Fintype.card {u : ρ // u ≠ x} < Fintype.card ρ :=
          Fintype.card_subtype_lt (p := fun u => u ≠ x) (x := x) (fun h => h rfl)
        have hlt' : Fintype.card {s : ι // s ≠ s0} < Fintype.card ι :=
          Fintype.card_subtype_lt (p := fun s => s ≠ s0) (x := s0) (fun h => h rfl)
        rw [← GDiagram.eval_mergeRow D x y hxy hx.symm s0 hiso hs0 M i j]
        exact ih _ (by omega) _ _ _ (D.mergeRow x y hxy hx.symm s0)
          (GDiagram.admissible_mergeRow D x y hxy hx.symm s0 hiso hs0 hD) rfl
    by_cases hcol : ∃ v, v ≠ D.pc ∧ (D.transpose.pdeg v = 2 ∨ D.transpose.pdeg v = 0)
    · obtain ⟨x, hx, h2 | h0⟩ := hcol
      · obtain ⟨a, b, hab, hb, hodd⟩ := U_pair D.transpose x h2
        have hlt : Fintype.card {u : ρ // u ≠ b} < Fintype.card ρ :=
          Fintype.card_subtype_lt (p := fun u => u ≠ b) (x := b) (fun h => h rfl)
        have hb' := ih _ (by omega) _ _ _ (D.transpose.avgRow a b hab hb).transpose
          (GDiagram.admissible_transpose _
            (GDiagram.admissible_avgRow D.transpose x hx a b hab hb hodd hDt)) rfl
        have he : (D.transpose.avgRow a b hab hb).transpose.eval M i j = D.eval M i j :=
          ((GDiagram.eval_transpose (D.transpose.avgRow a b hab hb).transpose M i j).symm.trans
            (GDiagram.eval_avgRow D.transpose x hx a b hab hb hodd M.transpose j i)).trans
            (GDiagram.eval_transpose D M i j)
        rwa [he] at hb'
      · have hiso := U_iso D.transpose x h0
        obtain ⟨s0, y, hxy, hs0⟩ := GDiagram.exists_merge_square D.transpose hDt x hx.symm
        have hlt : Fintype.card {v : κ // v ≠ x} < Fintype.card κ :=
          Fintype.card_subtype_lt (p := fun v => v ≠ x) (x := x) (fun h => h rfl)
        have hlt' : Fintype.card {s : ι // s ≠ s0} < Fintype.card ι :=
          Fintype.card_subtype_lt (p := fun s => s ≠ s0) (x := s0) (fun h => h rfl)
        have hb' := ih _ (by omega) _ _ _ (D.transpose.mergeRow x y hxy hx.symm s0).transpose
          (GDiagram.admissible_transpose _
            (GDiagram.admissible_mergeRow D.transpose x y hxy hx.symm s0 hiso hs0 hDt)) rfl
        have he : (D.transpose.mergeRow x y hxy hx.symm s0).transpose.eval M i j = D.eval M i j :=
          ((GDiagram.eval_transpose
              (D.transpose.mergeRow x y hxy hx.symm s0).transpose M i j).symm.trans
            (GDiagram.eval_mergeRow D.transpose x y hxy hx.symm s0 hiso hs0 M.transpose j i)).trans
            (GDiagram.eval_transpose D M i j)
        rwa [he] at hb'
    have hred : ∀ u, u ≠ D.pr → 4 ≤ D.pdeg u := by
      intro u hu
      have h2 : D.pdeg u ≠ 2 := fun h => hrow ⟨u, hu, Or.inl h⟩
      have h0 : D.pdeg u ≠ 0 := fun h => hrow ⟨u, hu, Or.inr h⟩
      obtain ⟨r, hr⟩ := GDiagram.pdeg_even D u
      omega
    have hcred : ∀ v, v ≠ D.transpose.pr → 4 ≤ D.transpose.pdeg v := by
      intro v hv
      have h2 : D.transpose.pdeg v ≠ 2 := fun h => hcol ⟨v, hv, Or.inl h⟩
      have h0 : D.transpose.pdeg v ≠ 0 := fun h => hcol ⟨v, hv, Or.inr h⟩
      obtain ⟨r, hr⟩ := GDiagram.pdeg_even D.transpose v
      omega
    by_cases hrc : Fintype.card {v : κ // v ≠ D.pc} ≤ Fintype.card {u : ρ // u ≠ D.pr}
    · obtain ⟨ord, S, h⟩ := GDiagram.exists_selection D hD hred hrc
      exact GDiagram.uniform_of_selection D ord S h M i j
    · obtain ⟨ord, S, h⟩ := GDiagram.exists_selection D.transpose hDt hcred
        (le_of_lt (not_le.1 hrc))
      rw [← GDiagram.eval_transpose D M i j]
      exact GDiagram.uniform_of_selection D.transpose ord S h M.transpose j i

/-- The uniform bound. -/
theorem GDiagram.uniform [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (hD : D.Admissible) (M : SignHadamard n) (i j : Fin n) :
    |D.eval M i j| ≤ 1 :=
  U_aux M i j _ ρ κ ι D hD rfl

/-- The uniform bound for `Fin` diagrams. -/
theorem Diagram.uniform (D : Diagram) (hD : D.Admissible) (M : SignHadamard n) (i j : Fin n) :
    |D.eval M i j| ≤ 1 := by
  rw [← Diagram.eval_toG]
  exact GDiagram.uniform D.toG ((Diagram.admissible_toG D).2 hD) M i j

end
end HadamardRecovery
end
