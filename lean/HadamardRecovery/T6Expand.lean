module

public import Mathlib
public import HadamardRecovery.T6Attach
public import HadamardRecovery.T6Gauge

/-! Route step S3a of Theorem 6: the induction on programs. "Every expected signed output is a
fixed finite linear combination of these functions. Start at the pinned corner"
(`paper/squares.tex`, line 44). Here the statement is made at fixed multipliers `W`, before any
expectation. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {d n : ℕ}

/-- The diagram without squares, with leaves `L` at the pin corner carrying the inputs `lk`. -/
def pointDiagram {L : Type} (lk : L → Fin d) : LDiagram d Unit Unit Empty L where
  pr := ()
  pc := ()
  x := Empty.elim
  y := Empty.elim
  a := Empty.elim
  b := Empty.elim
  corner _ _ := true
  lr _ := ()
  lc _ := ()
  lk := lk

lemma pointDiagram_admissible {L : Type} (lk : L → Fin d) : (pointDiagram lk).Admissible := by
  refine ⟨⟨rfl, fun s => s.elim, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · rintro (u | v) (u' | v')
    · exact .refl
    · exact .single rfl
    · exact .single rfl
    · exact .refl
  · intro _ _ _ _ _
    exact .refl
  · intro _ _ _ _ _
    exact .refl

lemma sum_unit_arrow (F : (Unit → Fin n) → ℝ) : ∑ σ, F σ = ∑ x, F (fun _ => x) :=
  (Equiv.sum_comp (Equiv.funUnique Unit (Fin n)).symm F).symm

lemma pointDiagram_evalW {L : Type} [Fintype L] [DecidableEq L] (lk : L → Fin d)
    (M : SignHadamard n) (W : Fin d → Fin n → Fin n → ℝ) (i j : Fin n) :
    (pointDiagram lk).evalW M W i j = ∏ l, W (lk l) i j := by
  unfold LDiagram.evalW pointDiagram
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.card_empty, pow_zero,
    div_one, sum_unit_arrow, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A product of three finite sums as one sum over the triples. -/
lemma sum_mul_sum_mul_sum {J1 J2 J3 : Type*} [Fintype J1] [Fintype J2] [Fintype J3]
    (f : J1 → ℝ) (g : J2 → ℝ) (h : J3 → ℝ) :
    (∑ a, f a) * (∑ b, g b) * (∑ c, h c)
      = ∑ t : (J1 × J2) × J3, f t.1.1 * g t.1.2 * h t.2 := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _

/-- Every gauged output entry of a fixed program, at fixed multipliers, is a fixed finite linear
combination of values of admissible decorated diagrams. The index set, the coefficients and the
diagrams do not depend on the order, the target or the multipliers. -/
theorem Prog.expansion (Y : Prog d) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (D : J → PackedLDiagram d),
      (∀ t, (D t).Admissible) ∧
      ∀ (n : ℕ) (M : SignHadamard n) (W : Fin d → Fin n → Fin n → ℝ) (i j : Fin n),
        gauge M (Y.eval M W) i j = ∑ t, c t * (D t).evalW M W i j := by
  induction Y with
  | input a =>
    refine ⟨Unit, inferInstance, fun _ => 1,
      fun _ => ⟨_, _, _, _, pointDiagram (fun _ : Unit => a)⟩,
      fun _ => pointDiagram_admissible _, fun n M W i j => ?_⟩
    have h : gauge M (Prog.eval M W (.input a)) i j = W a i j := gauge_input M (W a) i j
    simp [h, PackedLDiagram.evalW, pointDiagram_evalW]
  | one =>
    refine ⟨Unit, inferInstance, fun _ => 1,
      fun _ => ⟨_, _, _, _, pointDiagram (Empty.elim : Empty → Fin d)⟩,
      fun _ => pointDiagram_admissible _, fun n M W i j => ?_⟩
    have h : gauge M (Prog.eval M W (.one : Prog d)) i j = 1 := gauge_self M i j
    simp [h, PackedLDiagram.evalW, pointDiagram_evalW]
  | smul r P ih =>
    obtain ⟨J, _, c, D, hD, h⟩ := ih
    refine ⟨J, inferInstance, fun t => r * c t, D, hD, fun n M W i j => ?_⟩
    have e : gauge M (Prog.eval M W (.smul r P)) i j = r * gauge M (P.eval M W) i j := by
      change M.H i j * (r * P.eval M W i j) = r * (M.H i j * P.eval M W i j)
      ring
    rw [e, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  | add P Q ihP ihQ =>
    obtain ⟨J1, _, c1, D1, hD1, h1⟩ := ihP
    obtain ⟨J2, _, c2, D2, hD2, h2⟩ := ihQ
    refine ⟨J1 ⊕ J2, inferInstance, Sum.elim c1 c2, Sum.elim D1 D2, ?_, fun n M W i j => ?_⟩
    · rintro (t | t)
      exacts [hD1 t, hD2 t]
    have e : gauge M (Prog.eval M W (.add P Q)) i j
        = gauge M (P.eval M W) i j + gauge M (Q.eval M W) i j := by
      change M.H i j * (P.eval M W i j + Q.eval M W i j)
        = M.H i j * P.eval M W i j + M.H i j * Q.eval M W i j
      ring
    rw [e, h1, h2, Fintype.sum_sum_type]
    rfl
  | odd3 P Q R ihP ihQ ihR =>
    obtain ⟨J1, _, c1, D1, hD1, h1⟩ := ihP
    obtain ⟨J2, _, c2, D2, hD2, h2⟩ := ihQ
    obtain ⟨J3, _, c3, D3, hD3, h3⟩ := ihR
    choose G hG hGe using fun (t : J1 × J2) =>
      PackedLDiagram.glue (D1 t.1) (D2 t.2) (hD1 _) (hD2 _)
    choose F hF hFe using fun (t : (J1 × J2) × J3) =>
      PackedLDiagram.glue (G t.1) (D3 t.2) (hG _) (hD3 _)
    refine ⟨(J1 × J2) × J3, inferInstance, fun t => c1 t.1.1 * c2 t.1.2 * c3 t.2, F, hF,
      fun n M W i j => ?_⟩
    have e : gauge M (Prog.eval M W (.odd3 P Q R)) i j
        = gauge M (P.eval M W) i j * gauge M (Q.eval M W) i j * gauge M (R.eval M W) i j :=
      gauge_odd3 M _ _ _ i j
    rw [e, h1, h2, h3, sum_mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hFe, hGe]
    ring
  | prod3 P Q R ihP ihQ ihR =>
    obtain ⟨J1, _, c1, D1, hD1, h1⟩ := ihP
    obtain ⟨J2, _, c2, D2, hD2, h2⟩ := ihQ
    obtain ⟨J3, _, c3, D3, hD3, h3⟩ := ihR
    choose F hF hFe using fun (t : (J1 × J2) × J3) =>
      PackedLDiagram.compose (D1 t.1.1) (D2 t.1.2) (D3 t.2) (hD1 _) (hD2 _) (hD3 _)
    refine ⟨(J1 × J2) × J3, inferInstance, fun t => c1 t.1.1 * c2 t.1.2 * c3 t.2, F, hF,
      fun n M W i j => ?_⟩
    have e : gauge M (Prog.eval M W (.prod3 P Q R)) i j
        = (∑ y, ∑ a, squareSign M i y j a * gauge M (P.eval M W) i a *
            gauge M (Q.eval M W) y a * gauge M (R.eval M W) y j) / n :=
      gauge_triple M _ _ _ i j
    have e' : ∀ y a, squareSign M i y j a * gauge M (P.eval M W) i a *
          gauge M (Q.eval M W) y a * gauge M (R.eval M W) y j
        = ∑ t : (J1 × J2) × J3, c1 t.1.1 * c2 t.1.2 * c3 t.2 *
            (squareSign M i y j a * (D1 t.1.1).evalW M W i a * (D2 t.1.2).evalW M W y a *
              (D3 t.2).evalW M W y j) := by
      intro y a
      rw [h1, h2, h3, mul_assoc (squareSign M i y j a), mul_assoc (squareSign M i y j a),
        sum_mul_sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e]
    simp only [e', hFe]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_div_assoc, Finset.mul_sum]
    simp only [Finset.mul_sum]

end
end HadamardRecovery
end
