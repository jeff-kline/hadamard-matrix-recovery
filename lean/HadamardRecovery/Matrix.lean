module

public import Mathlib
public import HadamardRecovery.Squares

/-! Matrix estimates A5 (bridge composition) and A6 (averaging a leaf label). -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ}

def frob2 (X : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, X i j ^ 2

def gauge (M : SignHadamard n) (f : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => M.H i j * f i j

/-- (A Bᵀ C / n) entrywise. -/
def triple (A B C : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun x b => (∑ y, ∑ a, A x a * B y a * C y b) / n

lemma sum_sq_cols (M : SignHadamard n) (v : Fin n → ℝ) :
    ∑ i, (∑ a, M.H i a * v a) ^ 2 = (n : ℝ) * ∑ a, v a ^ 2 := by
  calc
    ∑ i, (∑ a, M.H i a * v a) ^ 2
        = ∑ i, ∑ a, ∑ b, (M.H i a * M.H i b) * (v a * v b) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a, ∑ b, (∑ i, M.H i a * M.H i b) * (v a * v b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
    _ = (n : ℝ) * ∑ a, v a ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [M.cols, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, reduceIte]
          ring

lemma sum_sq_rows (M : SignHadamard n) (v : Fin n → ℝ) :
    ∑ j, (∑ a, v a * M.H a j) ^ 2 = (n : ℝ) * ∑ a, v a ^ 2 := by
  have h := sum_sq_cols M.transpose v
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma frob2_swap (X : Fin n → Fin n → ℝ) : frob2 (fun i j => X j i) = frob2 X := by
  unfold frob2
  exact Finset.sum_comm

lemma frob2_mulH_left (M : SignHadamard n) (X : Fin n → Fin n → ℝ) :
    frob2 (fun i j => ∑ a, M.H i a * X a j) = (n : ℝ) * frob2 X := by
  unfold frob2
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => sum_sq_cols M (fun a => X a j)

lemma frob2_mulH_right (M : SignHadamard n) (X : Fin n → Fin n → ℝ) :
    frob2 (fun i j => ∑ a, X i a * M.H a j) = (n : ℝ) * frob2 X := by
  unfold frob2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => sum_sq_rows M (X i)

lemma frob2_mul_le (X Y : Fin n → Fin n → ℝ) :
    frob2 (fun x b => ∑ y, X x y * Y y b) ≤ frob2 X * frob2 Y := by
  unfold frob2
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  calc
    ∑ b, (∑ y, X x y * Y y b) ^ 2 ≤ ∑ b, (∑ y, X x y ^ 2) * ∑ y, Y y b ^ 2 :=
      Finset.sum_le_sum fun b _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ y, X x y ^ 2) * ∑ y, ∑ b, Y y b ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm

lemma frob2_nonneg' (X : Fin n → Fin n → ℝ) : 0 ≤ frob2 X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frob2_sum_le {m : ℕ} (X : Fin m → Fin n → Fin n → ℝ) :
    frob2 (fun i j => ∑ k, X k i j) ≤ (m : ℝ) * ∑ k, frob2 (X k) := by
  calc
    frob2 (fun i j => ∑ k, X k i j) ≤ ∑ i, ∑ j, (m : ℝ) * ∑ k, X k i j ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
        (f := fun k => X k i j)
    _ = (m : ℝ) * ∑ k, frob2 (X k) := by
      unfold frob2
      simp only [← Finset.mul_sum]
      congr 1
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

lemma frob2_two (Z U V : Fin n → Fin n → ℝ)
    (h : ∀ i j, Z i j ^ 2 ≤ 2 * (U i j ^ 2 + V i j ^ 2)) :
    frob2 Z ≤ 2 * (frob2 U + frob2 V) := by
  unfold frob2
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h i j

lemma abs_mul_le_one' {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc
    |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma sq_mul_le_of_abs {c : ℝ} (hc : |c| ≤ 1) (x : ℝ) : (c * x) ^ 2 ≤ x ^ 2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr hc)

lemma frob2_smul_le {c : ℝ} (hc : |c| ≤ 1) (X : Fin n → Fin n → ℝ) :
    frob2 (fun i j => c * X i j) ≤ frob2 X :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => sq_mul_le_of_abs hc _

lemma frob2_gauge (M : SignHadamard n) (f : Fin n → Fin n → ℝ) :
    frob2 (gauge M f) = frob2 f := by
  unfold frob2 gauge
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases M.sign i j with h | h <;> rw [h] <;> ring

lemma triple_HH_left (M : SignHadamard n) (hn : 0 < n) (C : Fin n → Fin n → ℝ) :
    triple M.H M.H C = C := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  funext x b
  unfold triple
  rw [div_eq_iff hn']
  have e : ∑ y, ∑ a, M.H x a * M.H y a * C y b = ∑ y, (∑ a, M.H x a * M.H y a) * C y b :=
    Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
  rw [e]
  simp only [M.rows, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, reduceIte]
  ring

lemma triple_HH_right (M : SignHadamard n) (hn : 0 < n) (A : Fin n → Fin n → ℝ) :
    triple A M.H M.H = A := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  funext x b
  unfold triple
  rw [div_eq_iff hn']
  have e : ∑ y, ∑ a, A x a * M.H y a * M.H y b = ∑ a, A x a * ∑ y, M.H y a * M.H y b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  simp only [M.cols, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]

lemma frob2_triple (A B C : Fin n → Fin n → ℝ) :
    frob2 (triple A B C)
      = frob2 (fun x b => ∑ y, ∑ a, A x a * B y a * C y b) / (n : ℝ) ^ 2 := by
  unfold frob2 triple
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [div_pow]

lemma frob2_triple_HFG (M : SignHadamard n) (hn : 0 < n) (F G : Fin n → Fin n → ℝ) :
    frob2 (triple M.H F G) ≤ frob2 F * frob2 G / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : (fun x b => ∑ y, ∑ a, M.H x a * F y a * G y b)
      = fun x b => ∑ a, M.H x a * ∑ y, F y a * G y b := by
    funext x b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h := frob2_mul_le (fun a y => F y a) G
  rw [frob2_swap F] at h
  rw [frob2_triple, e, frob2_mulH_left M (fun a b => ∑ y, F y a * G y b)]
  calc
    _ ≤ (n : ℝ) * (frob2 F * frob2 G) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = frob2 F * frob2 G / n := by rw [sq (n : ℝ), mul_div_mul_left _ _ hn']

lemma triple_sum_assoc (A B C : Fin n → Fin n → ℝ) :
    (fun x b => ∑ y, ∑ a, A x a * B y a * C y b)
      = fun x b => ∑ y, (∑ a, A x a * B y a) * C y b := by
  funext x b
  exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm

lemma frob2_mul_Ht (M : SignHadamard n) (E : Fin n → Fin n → ℝ) :
    frob2 (fun x y => ∑ a, E x a * M.H y a) = (n : ℝ) * frob2 E := by
  calc
    frob2 (fun x y => ∑ a, E x a * M.H y a)
        = frob2 (fun y x => ∑ a, E x a * M.H y a) :=
          (frob2_swap (fun x y => ∑ a, E x a * M.H y a)).symm
    _ = frob2 (fun y x => ∑ a, M.H y a * E x a) := by
          congr 1
          funext y x
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    _ = (n : ℝ) * frob2 (fun a x => E x a) := frob2_mulH_left M (fun a x => E x a)
    _ = (n : ℝ) * frob2 E := by rw [frob2_swap E]

lemma frob2_triple_EHG (M : SignHadamard n) (hn : 0 < n) (E G : Fin n → Fin n → ℝ) :
    frob2 (triple E M.H G) ≤ frob2 E * frob2 G / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h := frob2_mul_le (fun x y => ∑ a, E x a * M.H y a) G
  rw [frob2_mul_Ht M E] at h
  rw [frob2_triple, triple_sum_assoc]
  calc
    _ ≤ (n : ℝ) * frob2 E * frob2 G / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = frob2 E * frob2 G / n := by rw [sq (n : ℝ), mul_assoc, mul_div_mul_left _ _ hn']

lemma frob2_triple_EFH (M : SignHadamard n) (hn : 0 < n) (E F : Fin n → Fin n → ℝ) :
    frob2 (triple E F M.H) ≤ frob2 E * frob2 F / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h := frob2_mul_le E (fun a y => F y a)
  rw [frob2_swap F] at h
  rw [frob2_triple, triple_sum_assoc, frob2_mulH_right M (fun x y => ∑ a, E x a * F y a)]
  calc
    _ ≤ (n : ℝ) * (frob2 E * frob2 F) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = frob2 E * frob2 F / n := by rw [sq (n : ℝ), mul_div_mul_left _ _ hn']

lemma frob2_triple_EFG (E F G : Fin n → Fin n → ℝ) :
    frob2 (triple E F G) ≤ frob2 E * frob2 F * frob2 G / (n : ℝ) ^ 2 := by
  have h := frob2_mul_le E (fun a y => F y a)
  rw [frob2_swap F] at h
  rw [frob2_triple, triple_sum_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact (frob2_mul_le (fun x y => ∑ a, E x a * F y a) G).trans
    (mul_le_mul_of_nonneg_right h (frob2_nonneg' G))

lemma frob2_triple_HFH (M : SignHadamard n) (hn : 0 < n) (F : Fin n → Fin n → ℝ) :
    frob2 (triple M.H F M.H) ≤ frob2 F := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [frob2_triple, triple_sum_assoc,
    frob2_mulH_right M (fun x y => ∑ a, M.H x a * F y a),
    frob2_mulH_left M (fun a y => F y a), frob2_swap F]
  apply le_of_eq
  rw [div_eq_iff (pow_ne_zero 2 hn')]
  ring

lemma triple_expand (A B C E F G : Fin n → Fin n → ℝ) (a b c : ℝ) (x z : Fin n) :
    triple (fun i j => a * A i j + E i j) (fun i j => b * B i j + F i j)
        (fun i j => c * C i j + G i j) x z
      = a * b * c * triple A B C x z + a * b * triple A B G x z + a * c * triple A F C x z
        + b * c * triple E B C x z + a * triple A F G x z + b * triple E B G x z
        + c * triple E F C x z + triple E F G x z := by
  unfold triple
  simp only [← mul_div_assoc, Finset.mul_sum, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => by ring

/-- A5. Bridge composition. -/
theorem bridge_compose (M : SignHadamard n) (hn : 0 < n) (K : ℝ) (hK : 0 ≤ K)
    (f00 f01 f10 f11 : Fin n → Fin n → ℝ) (a00 a01 a10 a11 : ℝ)
    (ha00 : |a00| ≤ 1) (ha01 : |a01| ≤ 1) (ha10 : |a10| ≤ 1) (ha11 : |a11| ≤ 1)
    (hb00 : ∀ i j, |f00 i j| ≤ 1)
    (he00 : frob2 (fun i j => f00 i j - a00) ≤ K * Real.sqrt n)
    (he01 : frob2 (fun i j => f01 i j - a01) ≤ K * Real.sqrt n)
    (he10 : frob2 (fun i j => f10 i j - a10) ≤ K * Real.sqrt n)
    (he11 : frob2 (fun i j => f11 i j - a11) ≤ K * Real.sqrt n) :
    frob2 (fun i j => f00 i j * gauge M (triple (gauge M f01) (gauge M f11) (gauge M f10)) i j
                        - a00 * a01 * a11 * a10)
      ≤ 50 * (K + K ^ 2 + K ^ 3) * Real.sqrt n := by
  have _ := ha00
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : (1 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact h1n)
  have hs2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have gd : ∀ (f : Fin n → Fin n → ℝ) (a : ℝ),
      gauge M f = fun i j => a * M.H i j + gauge M (fun i j => f i j - a) i j := by
    intro f a
    funext i j
    unfold gauge
    ring
  obtain ⟨E, hE⟩ : ∃ E, E = gauge M (fun i j => f01 i j - a01) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = gauge M (fun i j => f11 i j - a11) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = gauge M (fun i j => f10 i j - a10) := ⟨_, rfl⟩
  have hEb : frob2 E ≤ K * Real.sqrt n := by rw [hE, frob2_gauge]; exact he01
  have hFb : frob2 F ≤ K * Real.sqrt n := by rw [hF, frob2_gauge]; exact he11
  have hGb : frob2 G ≤ K * Real.sqrt n := by rw [hG, frob2_gauge]; exact he10
  have hKs : 0 ≤ K * Real.sqrt n := mul_nonneg hK (Real.sqrt_nonneg _)
  let X : Fin 7 → Fin n → Fin n → ℝ :=
    ![fun i j => a01 * a11 * G i j, fun i j => a01 * a10 * triple M.H F M.H i j,
      fun i j => a11 * a10 * E i j, fun i j => a01 * triple M.H F G i j,
      fun i j => a11 * triple E M.H G i j, fun i j => a10 * triple E F M.H i j,
      triple E F G]
  have hT : triple (gauge M f01) (gauge M f11) (gauge M f10)
      = fun x z => a01 * a11 * a10 * M.H x z + ∑ k, X k x z := by
    rw [gd f01 a01, gd f11 a11, gd f10 a10, ← hE, ← hF, ← hG]
    funext x z
    rw [triple_expand, triple_HH_left M hn M.H, triple_HH_left M hn G,
      triple_HH_right M hn E, Fin.sum_univ_seven]
    change _ = a01 * a11 * a10 * M.H x z +
      (a01 * a11 * G x z + a01 * a10 * triple M.H F M.H x z + a11 * a10 * E x z
        + a01 * triple M.H F G x z + a11 * triple E M.H G x z + a10 * triple E F M.H x z
        + triple E F G x z)
    ring
  have two : ∀ U V : Fin n → Fin n → ℝ, frob2 U ≤ K * Real.sqrt n → frob2 V ≤ K * Real.sqrt n →
      frob2 U * frob2 V / n ≤ K ^ 2 := by
    intro U V hU hV
    rw [div_le_iff₀ hnR]
    calc
      frob2 U * frob2 V ≤ (K * Real.sqrt n) * (K * Real.sqrt n) :=
        mul_le_mul hU hV (frob2_nonneg' V) hKs
      _ = K ^ 2 * (Real.sqrt n * Real.sqrt n) := by ring
      _ = K ^ 2 * n := by rw [hs2]
  have three : frob2 E * frob2 F * frob2 G / (n : ℝ) ^ 2 ≤ K ^ 3 := by
    rw [div_le_iff₀ (pow_pos hnR 2)]
    calc
      frob2 E * frob2 F * frob2 G
          ≤ (K * Real.sqrt n) * (K * Real.sqrt n) * (K * Real.sqrt n) :=
        mul_le_mul (mul_le_mul hEb hFb (frob2_nonneg' F) hKs) hGb (frob2_nonneg' G)
          (mul_nonneg hKs hKs)
      _ = K ^ 3 * Real.sqrt n ^ 3 := by ring
      _ ≤ K ^ 3 * Real.sqrt n ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1 (by norm_num)) (pow_nonneg hK 3)
      _ = K ^ 3 * (Real.sqrt n * Real.sqrt n) ^ 2 := by ring
      _ = K ^ 3 * (n : ℝ) ^ 2 := by rw [hs2]
  have h0 : frob2 (X 0) ≤ K * Real.sqrt n := by
    change frob2 (fun i j => a01 * a11 * G i j) ≤ _
    exact (frob2_smul_le (abs_mul_le_one' ha01 ha11) G).trans hGb
  have h1 : frob2 (X 1) ≤ K * Real.sqrt n := by
    change frob2 (fun i j => a01 * a10 * triple M.H F M.H i j) ≤ _
    exact (frob2_smul_le (abs_mul_le_one' ha01 ha10) _).trans
      ((frob2_triple_HFH M hn F).trans hFb)
  have h2 : frob2 (X 2) ≤ K * Real.sqrt n := by
    change frob2 (fun i j => a11 * a10 * E i j) ≤ _
    exact (frob2_smul_le (abs_mul_le_one' ha11 ha10) E).trans hEb
  have h3 : frob2 (X 3) ≤ K ^ 2 := by
    change frob2 (fun i j => a01 * triple M.H F G i j) ≤ _
    exact (frob2_smul_le ha01 _).trans ((frob2_triple_HFG M hn F G).trans (two F G hFb hGb))
  have h4 : frob2 (X 4) ≤ K ^ 2 := by
    change frob2 (fun i j => a11 * triple E M.H G i j) ≤ _
    exact (frob2_smul_le ha11 _).trans ((frob2_triple_EHG M hn E G).trans (two E G hEb hGb))
  have h5 : frob2 (X 5) ≤ K ^ 2 := by
    change frob2 (fun i j => a10 * triple E F M.H i j) ≤ _
    exact (frob2_smul_le ha10 _).trans ((frob2_triple_EFH M hn E F).trans (two E F hEb hFb))
  have h6 : frob2 (X 6) ≤ K ^ 3 := by
    change frob2 (triple E F G) ≤ _
    exact (frob2_triple_EFG E F G).trans three
  have hsum := frob2_sum_le X
  rw [Fin.sum_univ_seven] at hsum
  have k2 : K ^ 2 ≤ K ^ 2 * Real.sqrt n := le_mul_of_one_le_right (pow_nonneg hK 2) hs1
  have k3 : K ^ 3 ≤ K ^ 3 * Real.sqrt n := le_mul_of_one_le_right (pow_nonneg hK 3) hs1
  have k2' : 0 ≤ K ^ 2 * Real.sqrt n := (pow_nonneg hK 2).trans k2
  have k3' : 0 ≤ K ^ 3 * Real.sqrt n := (pow_nonneg hK 3).trans k3
  have hpt : ∀ i j,
      f00 i j * gauge M (fun x z => a01 * a11 * a10 * M.H x z + ∑ k, X k x z) i j
          - a00 * a01 * a11 * a10
        = (a01 * a11 * a10) * (f00 i j - a00) + (f00 i j * M.H i j) * ∑ k, X k i j := by
    intro i j
    simp only [gauge]
    rcases M.sign i j with h | h <;> rw [h] <;> ring
  rw [hT]
  refine (frob2_two _ (fun i j => f00 i j - a00) (fun i j => ∑ k, X k i j) ?_).trans ?_
  · intro i j
    rw [hpt]
    have hH : |M.H i j| ≤ 1 := by
      rcases M.sign i j with h | h <;> rw [h] <;> norm_num
    refine add_sq_le.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
    · exact sq_mul_le_of_abs (abs_mul_le_one' (abs_mul_le_one' ha01 ha11) ha10) _
    · exact sq_mul_le_of_abs (abs_mul_le_one' (hb00 i j) hH) _
  · push_cast at hsum
    linarith

/-- A6. Averaging a leaf label. -/
theorem avg_leaf (hn : 0 < n) (g : Fin n → Fin n → ℝ) (a : ℝ) :
    frob2 (fun _ j => (∑ x, g x j) / n - a) ≤ frob2 (fun x j => g x j - a) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold frob2
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have key : (∑ x, (g x j - a)) ^ 2 ≤ (n : ℝ) * ∑ x, (g x j - a) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun x => g x j - a)
  have e : (∑ x, g x j) / n - a = (∑ x, (g x j - a)) / n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ a hn'.ne']
  have e2 : (n : ℝ) * ((∑ x, (g x j - a)) ^ 2 / (n : ℝ) ^ 2)
      = (∑ x, (g x j - a)) ^ 2 / n := by
    rw [sq (n : ℝ), ← mul_div_assoc, mul_div_mul_left _ _ hn'.ne']
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e, div_pow, e2,
    div_le_iff₀ hn', mul_comm (∑ x, (g x j - a) ^ 2)]
  exact key

end
end HadamardRecovery
end
