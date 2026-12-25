module

public import Mathlib
public import HadamardRecovery.T6Route

/-! Route steps S4 and S0 of Theorem 6 (`paper/squares.tex`, line 44): the probability bridge and
the triangular inversion that replaces the moment-cumulant formula. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

open MeasureTheory ProbabilityTheory

universe u

/-- A product is at most one plus the sum of the powers of its factors, of order the number of
factors. -/
lemma abs_prod_le_one_add_sum {L : Type*} [Fintype L] (x : L → ℝ) :
    |∏ l, x l| ≤ 1 + ∑ l, |x l| ^ Fintype.card L := by
  have hsum : 0 ≤ ∑ l, |x l| ^ Fintype.card L :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _
  rcases isEmpty_or_nonempty L with h | h
  · simp
  obtain ⟨l0, _, h0⟩ := Finset.exists_max_image Finset.univ (fun l => |x l|)
    Finset.univ_nonempty
  have h1 : |∏ l, x l| ≤ |x l0| ^ Fintype.card L := by
    rw [Finset.abs_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => h0 l (Finset.mem_univ _)
  have h2 : |x l0| ^ Fintype.card L ≤ ∑ l, |x l| ^ Fintype.card L :=
    Finset.single_le_sum (f := fun l => |x l| ^ Fintype.card L)
      (fun _ _ => pow_nonneg (abs_nonneg _) _) (Finset.mem_univ l0)
  linarith

/-- The joint moment of the leaf multipliers in the cells `c`: integrability, and the value
`leafMoment` of the kernel of `c`. -/
lemma cell_moment {d n : ℕ} {L : Type} [Fintype L] [DecidableEq L] (ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure ν] (hν : AllMoments ν) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : CellModel ν n P) (lk : L → Fin d)
    (c : L → Fin n × Fin n) :
    Integrable (fun ω => ∏ l, X.W (c l) ω (lk l)) P ∧
      (∫ ω, ∏ l, X.W (c l) ω (lk l) ∂P) = leafMoment ν lk (cellKer c) := by
  have hm : ∀ l, Measurable (fun ω => X.W (c l) ω (lk l)) := fun l =>
    (measurable_pi_apply (lk l)).comp (X.meas (c l))
  constructor
  · have hb : Integrable (fun ω => 1 + ∑ l, |X.W (c l) ω (lk l)| ^ Fintype.card L) P := by
      refine (integrable_const _).add (integrable_finsetSum _ fun l _ => ?_)
      have h : MeasurePreserving (X.W (c l)) P ν := ⟨X.meas (c l), X.law (c l)⟩
      exact h.integrable_comp_of_integrable (hν (lk l) (Fintype.card L))
    refine hb.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Finset.measurable_fun_prod (f := fun l ω => X.W (c l) ω (lk l)) Finset.univ
        fun l _ => hm l).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_prod_le_one_add_sum _
  let f : Fin n × Fin n → (Fin d → ℝ) → ℝ :=
    fun x w => ∏ l ∈ Finset.univ.filter (fun l => c l = x), w (lk l)
  have hfm : ∀ x, Measurable (f x) := fun x =>
    Finset.measurable_fun_prod (f := fun l (w : Fin d → ℝ) => w (lk l)) _
      fun l _ => measurable_pi_apply (lk l)
  have hf : ∀ x, AEStronglyMeasurable (f x) (P.map (X.W x)) := fun x =>
    (hfm x).aestronglyMeasurable
  have h1 : ∀ ω, ∏ l, X.W (c l) ω (lk l) = ∏ x, f x (X.W x ω) := by
    intro ω
    rw [← Finset.prod_fiberwise Finset.univ c]
    refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2]
  have h2 : ∀ x, ∫ ω, f x (X.W x ω) ∂P = ∫ w, f x w ∂ν := by
    intro x
    have h := integral_map (X.meas x).aemeasurable (hf x)
    rw [X.law x] at h
    exact h.symm
  simp only [h1]
  rw [X.indep.integral_fun_prod_comp (fun x => (X.meas x).aemeasurable) hf]
  simp only [h2]
  have himage : Finset.univ.image (fun l => Finset.univ.filter fun l' => cellKer c l l' = true)
      = (Finset.univ.image c).image (fun x => Finset.univ.filter fun l => c l = x) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun l _ => ?_
    ext l'
    simp [cellKer, eq_comm]
  unfold leafMoment
  rw [himage, Finset.prod_image]
  · symm
    refine Finset.prod_subset (Finset.subset_univ _) fun x _ hx => ?_
    have h0 : Finset.univ.filter (fun l => c l = x) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun l _ h =>
        hx (Finset.mem_image.2 ⟨l, Finset.mem_univ _, h⟩)
    simp [h0]
  · intro x hx y _ hxy
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    have h : l ∈ Finset.univ.filter (fun l' => c l' = c l) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    have hxy' : Finset.univ.filter (fun l' => c l' = c l)
        = Finset.univ.filter (fun l' => c l' = y) := hxy
    rw [hxy'] at h
    exact (Finset.mem_filter.1 h).2

/-- The probability bridge (route steps S4a and S0): the value of a decorated diagram on the cell
model is integrable, and its expectation is the diagram sum with the product of leaf multipliers
replaced by their joint moment, which by independence across cells and the common law `ν` is
`leafMoment ν D.lk` of the kernel of the cell assignment. -/
theorem LDiagram.bridge {d : ℕ} {ρ κ ι L : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
    (D : LDiagram d ρ κ ι L) (ν : Measure (Fin d → ℝ)) (hν : AllMoments ν) {n : ℕ}
    (M : SignHadamard n) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : CellModel ν n P) (i j : Fin n) :
    Integrable (fun ω => D.evalW M (X.W' ω) i j) P ∧
      (∫ ω, D.evalW M (X.W' ω) i j ∂P) =
        (∑ σ : ρ → Fin n, ∑ τ : κ → Fin n,
          if σ D.pr = i ∧ τ D.pc = j then
            (∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s))) *
              leafMoment ν D.lk (cellKer fun l => (σ (D.lr l), τ (D.lc l))) else 0)
          / (n : ℝ) ^ Fintype.card ι := by
  have : IsProbabilityMeasure ν := ⟨by
    rw [← X.law (i, j), Measure.map_apply (X.meas (i, j)) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have key := fun (σ : ρ → Fin n) (τ : κ → Fin n) =>
    cell_moment ν hν X D.lk fun l => (σ (D.lr l), τ (D.lc l))
  let S := fun (σ : ρ → Fin n) (τ : κ → Fin n) =>
    ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s))
  let T := fun (σ : ρ → Fin n) (τ : κ → Fin n) (ω : Ω) =>
    if σ D.pr = i ∧ τ D.pc = j then
      S σ τ * ∏ l, X.W (σ (D.lr l), τ (D.lc l)) ω (D.lk l) else 0
  have hT : ∀ σ τ, Integrable (T σ τ) P := by
    intro σ τ
    by_cases h : σ D.pr = i ∧ τ D.pc = j
    · simp only [T, ite_eq_left h]
      exact (key σ τ).1.const_mul _
    · simp only [T, ite_eq_right h]
      exact integrable_zero _ _ _
  have hTi : ∀ σ τ, ∫ ω, T σ τ ω ∂P = if σ D.pr = i ∧ τ D.pc = j then
      S σ τ * leafMoment ν D.lk (cellKer fun l => (σ (D.lr l), τ (D.lc l))) else 0 := by
    intro σ τ
    by_cases h : σ D.pr = i ∧ τ D.pc = j
    · simp only [T, ite_eq_left h]
      rw [integral_const_mul, (key σ τ).2]
    · simp only [T, ite_eq_right h, integral_zero]
  have hsum : ∀ σ, Integrable (fun ω => ∑ τ, T σ τ ω) P := fun σ =>
    integrable_finsetSum _ fun τ _ => hT σ τ
  have e : (fun ω => D.evalW M (X.W' ω) i j)
      = fun ω => (∑ σ, ∑ τ, T σ τ ω) / (n : ℝ) ^ Fintype.card ι := rfl
  rw [e]
  refine ⟨(integrable_finsetSum _ fun σ _ => hsum σ).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun σ _ => hsum σ]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ fun τ _ => hT σ τ]
  exact Finset.sum_congr rfl fun τ _ => hTi σ τ

/-- Inversion of the summation over the elements below, on a finite partial order. -/
lemma finite_inversion {α : Type*} [Fintype α] [PartialOrder α] [DecidableLE α]
    (m : α → ℝ) : ∃ w : α → ℝ, ∀ τ, m τ = ∑ π ∈ Finset.univ.filter (· ≤ τ), w π := by
  classical
  have wf : WellFounded ((· < ·) : α → α → Prop) := wellFounded_lt
  let w : α → ℝ := wf.fix fun τ w =>
    m τ - ∑ π ∈ (Finset.univ.filter (· < τ)).attach, w π.1 (Finset.mem_filter.1 π.2).2
  have hw : ∀ τ, w τ = m τ - ∑ π ∈ Finset.univ.filter (· < τ), w π := by
    intro τ
    rw [← Finset.sum_attach (Finset.univ.filter (· < τ)) w]
    exact wf.fix_eq _ τ
  refine ⟨w, fun τ => ?_⟩
  have h : Finset.univ.filter (· ≤ τ) = insert τ (Finset.univ.filter (· < τ)) := by
    ext π
    simp [le_iff_eq_or_lt]
  rw [h, Finset.sum_insert (by simp), hw τ, sub_add_cancel]

/-- Triangular inversion on the finite lattice of relations on the leaves (route step S4b), in
place of the moment-cumulant formula of `paper/squares.tex`, line 44. Every function `m` of
relations is a sum of weights over the relations below its argument. The weights depend only on
`m`, hence not on the order or the target. -/
theorem partition_inversion {L : Type} [Fintype L] [DecidableEq L] (m : (L → L → Bool) → ℝ) :
    ∃ w : (L → L → Bool) → ℝ, ∀ τ : L → L → Bool,
      m τ = ∑ π : L → L → Bool, if (∀ l l', π l l' = true → τ l l' = true) then w π else 0 := by
  have key : ∀ m : (L → L → Bool) → ℝ, ∃ w : (L → L → Bool) → ℝ,
      ∀ τ, m τ = ∑ π ∈ Finset.univ.filter (· ≤ τ), w π := finite_inversion
  obtain ⟨w, hw⟩ := key m
  refine ⟨w, fun τ => ?_⟩
  rw [hw τ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => if_congr ?_ rfl rfl
  exact ⟨fun h l l' => Bool.le_iff_imp.1 (h l l'), fun h l l' => Bool.le_iff_imp.2 (h l l')⟩

end
end HadamardRecovery
end
