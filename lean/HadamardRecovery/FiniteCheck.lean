module

public import HadamardRecovery.FiniteDefs

/-! Boolean checkers for one tail step over `ℚ`, and their soundness. -/

@[expose] public section
namespace HadamardRecovery

/-- Boolean form of `PivotsOK`. -/
def checkPivots (mom : List ℚ) (powers : List ℕ) : Bool :=
  (pivots powers.length (borderedGram mom powers)).dropLast.all (fun h => decide (0 < h)) &&
    decide (0 < residual mom powers) && decide (residual mom powers < 1)

lemma pivotsOK_of_check {mom : List ℚ} {powers : List ℕ}
    (h : checkPivots mom powers = true) : PivotsOK mom powers := by
  simp only [checkPivots, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Boolean form of `TailStep`; `V` is the numerator of `v'` in millionths. -/
def checkStep (p : ℚ) (dm ds : ℕ) (v v' : ℚ) (V : ℤ) : Bool :=
  checkPivots (matMoments v (4 * dm + 2)) (oddPowers dm) &&
    decide (0 < matE v dm) && decide (matE v dm < v) &&
    decide (0 < matT v (matE v dm)) && decide (matT v (matE v dm) < 1) &&
    checkPivots (gaussMoments (matS v dm) (4 * ds + 2)) (oddPowers ds) &&
    decide (0 < scalE p (matS v dm) ds) &&
    decide (scalE p (matS v dm) ds < matS v dm / (1 + matS v dm)) &&
    decide (v' = (V : ℚ) / 10 ^ 6) &&
    decide ((V : ℚ) - 1 < 10 ^ 6 * scalW p (matS v dm) ds) &&
    decide (10 ^ 6 * scalW p (matS v dm) ds ≤ (V : ℚ)) &&
    decide (v' < v)

lemma gridUp_eq_of_bounds (w : ℚ) (V : ℤ) (h1 : (V : ℚ) - 1 < 10 ^ 6 * w)
    (h2 : 10 ^ 6 * w ≤ (V : ℚ)) : gridUp w = (V : ℚ) / 10 ^ 6 := by
  unfold gridUp
  rw [Int.ceil_eq_iff.mpr ⟨h1, h2⟩]

lemma le_gridUp (w : ℚ) : w ≤ gridUp w := by
  unfold gridUp
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact Int.le_ceil _

lemma tailStep_of_check {p : ℚ} {dm ds : ℕ} {v v' : ℚ} (V : ℤ)
    (h : checkStep p dm ds v v' V = true) : TailStep p dm ds v v' := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, h1⟩, h2⟩, h3⟩, h4⟩, hs⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have hg : gridUp (scalW p (matS v dm) ds) = v' := by
    rw [h7]
    exact gridUp_eq_of_bounds _ _ h8 h9
  refine ⟨⟨pivotsOK_of_check hm, h1, h2, h3, h4⟩, ⟨pivotsOK_of_check hs, h5, h6⟩, ?_, hg, h10⟩
  rw [← hg]
  exact le_gridUp _

end HadamardRecovery
end
