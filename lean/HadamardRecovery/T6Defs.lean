module

public import Mathlib
public import HadamardRecovery.Matrix

/-! Shared definitions for Theorem 6 of Part S (`paper/squares.tex`, lines 4 to 13): the class
of outputs, its evaluation on the physical arrays, the moment hypothesis and the cell model.

The class (`paper/squares.tex`, line 5): "Consider arrays $H\circ W^{(a)}$ with independent
identically distributed real cell vectors $(W^{(a)}_{ij})_a$, having fixed finite moments of every
order. Include the constant multiplier one. Use fixed linear combinations, odd entrywise products,
and matrix products $AB^\top C/n$. Longer alternating odd products with the corresponding
normalization follow by composition. All coefficients and program sizes are fixed."

The gauge $S(Y) = H\circ Y$ of line 4 is the existing `gauge`, and $AB^\top C/n$ is the existing
`triple` (`Matrix.lean`). -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

open MeasureTheory ProbabilityTheory

universe u

/-- A fixed program over `d` input coordinates (`paper/squares.tex`, line 5). Its size and its
coefficients are fixed because a program is a finite term with real coefficients. -/
inductive Prog (d : ℕ) : Type
  /-- The physical input array $H\circ W^{(a)}$ ("Consider arrays $H\circ W^{(a)}$", line 5). -/
  | input : Fin d → Prog d
  /-- The array $H$ itself ("Include the constant multiplier one", line 5). -/
  | one : Prog d
  /-- A scalar multiple ("Use fixed linear combinations", line 5). -/
  | smul : ℝ → Prog d → Prog d
  /-- A sum ("Use fixed linear combinations", line 5). -/
  | add : Prog d → Prog d → Prog d
  /-- The entrywise product $A\circ B\circ C$ of three outputs ("odd entrywise products",
  line 5). Longer odd products are nested ternary products. -/
  | odd3 : Prog d → Prog d → Prog d → Prog d
  /-- The matrix product $AB^\top C/n$ ("matrix products $AB^\top C/n$", line 5). Longer
  alternating products "follow by composition" (line 5) and are nested ternary products. -/
  | prod3 : Prog d → Prog d → Prog d → Prog d

namespace Prog

variable {d n : ℕ}

/-- The output of a program on the physical arrays: input `a` is the array with entries
`M.H i j * W a i j`, that is $H\circ W^{(a)}$ (`paper/squares.tex`, line 5), and `one` is
$H$, the input with multiplier one. -/
def eval (M : SignHadamard n) (W : Fin d → Fin n → Fin n → ℝ) : Prog d → Fin n → Fin n → ℝ
  | .input a => fun i j => M.H i j * W a i j
  | .one => M.H
  | .smul c P => fun i j => c * eval M W P i j
  | .add P Q => fun i j => eval M W P i j + eval M W Q i j
  | .odd3 P Q R => fun i j => eval M W P i j * eval M W Q i j * eval M W R i j
  | .prod3 P Q R => triple (eval M W P) (eval M W Q) (eval M W R)

end Prog

/-- "having fixed finite moments of every order" (`paper/squares.tex`, line 5): every
coordinate of the cell vector has a finite absolute moment of every order `k : ℕ`. -/
def AllMoments {d : ℕ} (ν : Measure (Fin d → ℝ)) : Prop :=
  ∀ (a : Fin d) (k : ℕ), Integrable (fun w : Fin d → ℝ => |w a| ^ k) ν

/-- "independent identically distributed real cell vectors $(W^{(a)}_{ij})_a$"
(`paper/squares.tex`, line 5). The cell vectors `W c`, one for each cell `c = (i, j)`, are
measurable maps into `Fin d → ℝ`, independent across cells, each with law `ν`. Coordinates within
one cell may be dependent. The law `ν` is a parameter, so it does not depend on the target. -/
structure CellModel {d : ℕ} (ν : Measure (Fin d → ℝ)) (n : ℕ) {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) : Type u where
  /-- The cell vector at cell `c = (i, j)`: its coordinate `a` is $W^{(a)}_{ij}$. -/
  W : Fin n × Fin n → Ω → (Fin d → ℝ)
  /-- Each cell vector is a random variable. -/
  meas : ∀ c, Measurable (W c)
  /-- "independent": the cell vectors are independent across cells. -/
  indep : iIndepFun W P
  /-- "identically distributed": each cell vector has law `ν`. -/
  law : ∀ c, P.map (W c) = ν

/-- The input arrays at the sample point `ω`: `X.W' ω a i j` is $W^{(a)}_{ij}(\omega)$. -/
def CellModel.W' {d n : ℕ} {ν : Measure (Fin d → ℝ)} {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} (X : CellModel ν n P) (ω : Ω) : Fin d → Fin n → Fin n → ℝ :=
  fun a i j => X.W (i, j) ω a

end
end HadamardRecovery
end
