module

public import Mathlib

/-! Exact rational transfers used by the two four-step tails (`paper/main.tex`, lines 746 and
1007; `verification/tailcheck.py` and `verification/channels.py` lines 72 to 81).

The definitions are computational, built on lists, so that the kernel can evaluate them. The
lemmas after each recursion state it in the form printed in the paper. What the moments, the
residuals and the transfer maps mean for the decoder is taken from the paper. -/

@[expose] public section
namespace HadamardRecovery

/-! ### Matrix moments -/

/-- The list `[h_n, h_{n-1}, ..., h_0]` of the matrix moments at input variance `v`, with
`h_0 = 1` and `h_k = h_{k-1} + v * Σ_{0 ≤ u ≤ k-2, u even} h_u h_{k-2-u}`
(`paper/main.tex`, line 516). In the step, `k = n + 1`, `h` is the previous list, and
`h.getD i 0` is `h_{n-i}`. -/
def matMomentsRev (v : ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 =>
    let h := matMomentsRev v n
    (h.headD 0 + v * ((List.range n).map fun u =>
      if u % 2 = 0 then h.getD (n - u) 0 * h.getD (u + 1) 0 else 0).sum) :: h

/-- The matrix moment `h_k` (`paper/main.tex`, line 516). -/
def matMom (v : ℚ) (k : ℕ) : ℚ := (matMomentsRev v k).headD 0

/-- The list `[h_0, ..., h_n]` (`paper/main.tex`, line 516). -/
def matMoments (v : ℚ) (n : ℕ) : List ℚ := (matMomentsRev v n).reverse

lemma matMomentsRev_succ (v : ℚ) (n : ℕ) :
    matMomentsRev v (n + 1) = matMom v (n + 1) :: matMomentsRev v n := rfl

lemma matMomentsRev_getD (v : ℚ) :
    ∀ n i : ℕ, i ≤ n → (matMomentsRev v n).getD i 0 = matMom v (n - i)
  | 0, i, hi => by
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rfl
  | _ + 1, 0, _ => rfl
  | n + 1, i + 1, hi => by
    rw [matMomentsRev_succ, List.getD_cons_succ,
      matMomentsRev_getD v n i (Nat.le_of_succ_le_succ hi), Nat.add_sub_add_right]

lemma matMom_zero (v : ℚ) : matMom v 0 = 1 := rfl

/-- The recurrence of `paper/main.tex`, line 516, at `k = n + 1`. -/
lemma matMom_succ (v : ℚ) (n : ℕ) :
    matMom v (n + 1) = matMom v n + v * ((List.range n).map fun u =>
      if u % 2 = 0 then matMom v u * matMom v (n - 1 - u) else 0).sum := by
  refine congrArg (fun z => matMom v n + v * z)
    (congrArg List.sum (List.map_congr_left fun u hu => ?_))
  rw [List.mem_range] at hu
  split
  · have h : n - (u + 1) = n - 1 - u := by omega
    rw [matMomentsRev_getD v n (n - u) (Nat.sub_le _ _), matMomentsRev_getD v n (u + 1) hu,
      Nat.sub_sub_self hu.le, h]
  · rfl

lemma matMoments_eq (v : ℚ) : ∀ n : ℕ, matMoments v n = (List.range (n + 1)).map (matMom v)
  | 0 => rfl
  | n + 1 => by
    change (matMom v (n + 1) :: matMomentsRev v n).reverse = _
    rw [List.reverse_cons, List.range_succ (n := n + 1), List.map_append, List.map_cons,
      List.map_nil]
    exact congrArg (· ++ [matMom v (n + 1)]) (matMoments_eq v n)

/-! ### Scalar Gaussian moments -/

/-- The list `[m_n, ..., m_0]` of the moments of `R = 1 + √s G`, with `m_0 = m_1 = 1` and
`m_k = m_{k-1} + (k-1) s m_{k-2}` (`paper/main.tex`, line 532). In the step, `k = n + 1`;
at `n = 0` the second term vanishes, which gives `m_1 = 1`. -/
def gaussMomentsRev (s : ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 =>
    let h := gaussMomentsRev s n
    (h.headD 0 + (n : ℚ) * s * h.getD 1 0) :: h

/-- The scalar moment `m_k` (`paper/main.tex`, line 532). -/
def gaussMom (s : ℚ) (k : ℕ) : ℚ := (gaussMomentsRev s k).headD 0

/-- The list `[m_0, ..., m_n]` (`paper/main.tex`, line 532). -/
def gaussMoments (s : ℚ) (n : ℕ) : List ℚ := (gaussMomentsRev s n).reverse

lemma gaussMom_zero (s : ℚ) : gaussMom s 0 = 1 := rfl

lemma gaussMom_one (s : ℚ) : gaussMom s 1 = 1 := by
  change 1 + ((0 : ℕ) : ℚ) * s * 0 = 1
  simp

/-- The recurrence of `paper/main.tex`, line 532, at `k = n + 2`. -/
lemma gaussMom_add_two (s : ℚ) (n : ℕ) :
    gaussMom s (n + 2) = gaussMom s (n + 1) + ((n + 1 : ℕ) : ℚ) * s * gaussMom s n := by
  cases n <;> rfl

lemma gaussMoments_eq (s : ℚ) :
    ∀ n : ℕ, gaussMoments s n = (List.range (n + 1)).map (gaussMom s)
  | 0 => rfl
  | n + 1 => by
    change (gaussMom s (n + 1) :: gaussMomentsRev s n).reverse = _
    rw [List.reverse_cons, List.range_succ (n := n + 1), List.map_append, List.map_cons,
      List.map_nil]
    exact congrArg (· ++ [gaussMom s (n + 1)]) (gaussMoments_eq s n)

/-! ### Gram matrix and residual -/

/-- The exponents `1, 3, ..., 2d+1`: of `z_i = x (x^* x)^i`, `0 ≤ i ≤ d`, and of the odd
powers of `R` (`paper/main.tex`, lines 512 and 532). -/
def oddPowers (d : ℕ) : List ℕ := (List.range (d + 1)).map fun i => 2 * i + 1

/-- The Gram matrix, as a list of rows, on the given powers followed by the unit (power `0`,
last). The entry for powers `i` and `j` is the moment of index `i + j`. This gives
`⟨z_i, z_j⟩ = h_{2(i+j+1)}`, `⟨1, z_i⟩ = h_{2i+1}` and `⟨1, 1⟩ = 1`
(`paper/main.tex`, lines 514 and 546). -/
def borderedGram (mom : List ℚ) (powers : List ℕ) : List (List ℚ) :=
  let idx := powers ++ [0]
  idx.map fun i => idx.map fun j => mom.getD (i + j) 0

/-- One Schur complement step on the leading entry: each later entry `x` of a later row
becomes `x - y * r / p`, with `p` the leading entry, `r` the first entry of that row and `y`
the entry of the first row above `x` (`paper/main.tex`, line 546;
`verification/certify.py`, lines 9 to 12). -/
def schurStep : List (List ℚ) → List (List ℚ)
  | [] => []
  | top :: rows => rows.map fun row =>
      List.zipWith (fun x y => x - y * row.headD 0 / top.headD 0) row.tail top.tail

/-- The leading entry of a matrix given as a list of rows. -/
def corner (M : List (List ℚ)) : ℚ := (M.headD []).headD 0

/-- The leading entries met in `n` successive Schur steps, followed by the leading entry of
what remains (`paper/main.tex`, line 546). -/
def pivots : ℕ → List (List ℚ) → List ℚ
  | 0, M => [corner M]
  | n + 1, M => corner M :: pivots n (schurStep M)

/-- The squared residual of projecting the unit, computed as the last successive Schur
complement with the unit last (`paper/main.tex`, line 546). -/
def residual (mom : List ℚ) (powers : List ℕ) : ℚ :=
  (pivots powers.length (borderedGram mom powers)).getLastD 0

/-- All pivots before the unit are positive and the residual lies strictly between `0` and `1`
(the assertions of `verification/certify.py`, lines 11 and 13). -/
def PivotsOK (mom : List ℚ) (powers : List ℕ) : Prop :=
  (∀ h ∈ (pivots powers.length (borderedGram mom powers)).dropLast, 0 < h) ∧
    0 < residual mom powers ∧ residual mom powers < 1

/-! ### Transfer maps -/

/-- The matrix residual `e` at input variance `v` and degree index `d`
(`paper/main.tex`, lines 512 to 516). -/
def matE (v : ℚ) (d : ℕ) : ℚ := residual (matMoments v (4 * d + 2)) (oddPowers d)

/-- `t = v e / (v - e)` (`paper/main.tex`, line 522, equation (1)). -/
def matT (v e : ℚ) : ℚ := v * e / (v - e)

/-- The matrix transfer `s = t / (1 - t)` (`paper/main.tex`, lines 522 to 528). -/
def matS (v : ℚ) (d : ℕ) : ℚ := matT v (matE v d) / (1 - matT v (matE v d))

/-- The scalar residual `e' = (1 - p) e_s` at observed fraction `p`
(`paper/main.tex`, line 532). -/
def scalE (p s : ℚ) (d : ℕ) : ℚ :=
  (1 - p) * residual (gaussMoments s (4 * d + 2)) (oddPowers d)

/-- The scalar transfer `w = 1 / (1/e' - 1 - 1/s)` (`paper/main.tex`, line 534,
equation (2)). -/
def scalW (p s : ℚ) (d : ℕ) : ℚ := 1 / (1 / scalE p s d - 1 - 1 / s)

/-- Rounding up in millionths, `⌈10^6 w⌉ / 10^6` (`paper/main.tex`, line 546). -/
def gridUp (w : ℚ) : ℚ := (⌈10 ^ 6 * w⌉ : ℚ) / 10 ^ 6

/-- The conditions for one matrix step: positive pivots, `0 < e < v` and `0 < t < 1`
(`paper/main.tex`, lines 520 to 528; `verification/certify.py`, lines 21 and 23). -/
def MatStepOK (v : ℚ) (d : ℕ) : Prop :=
  PivotsOK (matMoments v (4 * d + 2)) (oddPowers d) ∧ 0 < matE v d ∧ matE v d < v ∧
    0 < matT v (matE v d) ∧ matT v (matE v d) < 1

/-- The conditions for one scalar step: positive pivots and `0 < e' < s / (1 + s)`
(`verification/certify.py`, line 31). -/
def ScalStepOK (p s : ℚ) (d : ℕ) : Prop :=
  PivotsOK (gaussMoments s (4 * d + 2)) (oddPowers d) ∧ 0 < scalE p s d ∧
    scalE p s d < s / (1 + s)

/-- One step of a tail, from input variance `v` to `v'`, with observed fraction `p`, matrix
degree index `dm` and scalar degree index `ds`: the matrix and scalar conditions hold, the
computed variance `w` is at most `v'`, `v'` is exactly `w` rounded up in millionths, and `v'`
is strictly below `v` (`paper/main.tex`, lines 746 and 1007). -/
def TailStep (p : ℚ) (dm ds : ℕ) (v v' : ℚ) : Prop :=
  MatStepOK v dm ∧ ScalStepOK p (matS v dm) ds ∧ scalW p (matS v dm) ds ≤ v' ∧
    gridUp (scalW p (matS v dm) ds) = v' ∧ v' < v

end HadamardRecovery
end
