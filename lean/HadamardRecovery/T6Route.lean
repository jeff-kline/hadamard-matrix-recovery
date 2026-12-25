module

public import Mathlib
public import HadamardRecovery.GDiagram
public import HadamardRecovery.T6Defs

/-! Route statements for Theorem 6 of Part S (`paper/squares.tex`, line 44, "From programs to
diagrams", and line 110).

A decorated diagram is a `GDiagram` with leaves: each leaf sits at a row and a column and carries
one input coordinate. Its value `evalW` at fixed multipliers `W` is the diagram sum with the
product of the leaf multipliers inserted. The route is:

* `PackedLDiagram.glue` and `PackedLDiagram.compose` (proved in `T6Attach.lean`): every gauged
  output of a program is a fixed linear combination of values of admissible decorated diagrams
  ("Expanding a cubic matrix product attaches a square at the current corner ... Odd entrywise
  products expand at the same corner without a sign. Attaching a square preserves all link
  connectivities", line 44);
* `LDiagram.bridge` (proved in `T6Bridge.lean`): the expectation of `evalW` replaces the product
  of leaf multipliers by the joint moment of the leaves, which by independence across cells is a
  product over the cells of single-cell moments;
* `partition_inversion` (`T6Bridge.lean`): a triangular inversion on the finite lattice of
  relations on the leaves, which replaces the moment-cumulant formula of line 44 (only the
  existence of weights independent of `n` and of the target is used);
* `LDiagram.quotient` (`T6Quotient.lean`): the sum over assignments that put related leaves in
  one cell is the value of an admissible diagram on the quotient vertex types ("For each block
  identify its rows and its columns. There is no distinctness constraint between blocks.
  Identifying two corners preserves connected links", line 44). -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

open MeasureTheory ProbabilityTheory

universe u

/-- A pinned square diagram with leaves of type `L`: leaf `l` sits at row `lr l` and column
`lc l` and carries the input coordinate `lk l`. -/
structure LDiagram (d : ℕ) (ρ κ ι L : Type) extends GDiagram ρ κ ι where
  /-- Row of each leaf. -/
  lr : L → ρ
  /-- Column of each leaf. -/
  lc : L → κ
  /-- Input coordinate carried by each leaf. -/
  lk : L → Fin d

/-- The kernel of a cell assignment of the leaves: two leaves are related when they sit in the same
cell. -/
def cellKer {L : Type} {n : ℕ} (c : L → Fin n × Fin n) : L → L → Bool :=
  fun l l' => decide (c l = c l')

/-- The joint moment of the leaf coordinates `lk` for the partition of the leaves into the classes
of `τ`: the product, over the distinct classes `B`, of the single-cell moment
`∫ ∏_{l ∈ B} w (lk l) dν`. For `τ = cellKer c` this is the expectation of the product of the leaf
multipliers placed in the cells `c`. -/
def leafMoment {d : ℕ} {L : Type} [Fintype L] [DecidableEq L] (ν : Measure (Fin d → ℝ))
    (lk : L → Fin d) (τ : L → L → Bool) : ℝ :=
  ∏ B ∈ Finset.univ.image (fun l => Finset.univ.filter fun l' => τ l l' = true),
    ∫ w, ∏ l ∈ B, w (lk l) ∂ν

namespace LDiagram

variable {d n : ℕ} {ρ κ ι L : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]

/-- The value of a decorated diagram at fixed multipliers `W`: the sum over all assignments with
the pins at `(i, j)` of the product of square signs times the product of the leaf multipliers,
divided by `n ^ k`. -/
def evalW (D : LDiagram d ρ κ ι L) (M : SignHadamard n) (W : Fin d → Fin n → Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  (∑ σ : ρ → Fin n, ∑ τ : κ → Fin n,
      if σ D.pr = i ∧ τ D.pc = j then
        (∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s))) *
          ∏ l, W (D.lk l) (σ (D.lr l)) (τ (D.lc l)) else 0)
    / (n : ℝ) ^ Fintype.card ι

/-- Admissibility of a decorated diagram: the underlying diagram is admissible and every leaf sits
at a corner. -/
def Admissible (D : LDiagram d ρ κ ι L) : Prop :=
  D.toGDiagram.Admissible ∧ ∀ l, D.corner (D.lr l) (D.lc l) = true

/-- The diagram sum restricted to the assignments under which leaves related by `π` sit in the
same cell. No distinctness is imposed between different classes. -/
def restrictedSum (D : LDiagram d ρ κ ι L) (π : L → L → Bool) (M : SignHadamard n)
    (i j : Fin n) : ℝ :=
  (∑ σ : ρ → Fin n, ∑ τ : κ → Fin n,
      if σ D.pr = i ∧ τ D.pc = j ∧
          ∀ l l', π l l' = true → cellKer (fun l₀ => (σ (D.lr l₀), τ (D.lc l₀))) l l' = true then
        ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0)
    / (n : ℝ) ^ Fintype.card ι

end LDiagram

/-- A decorated diagram together with its finite vertex, square and leaf types. -/
structure PackedLDiagram (d : ℕ) : Type 1 where
  /-- Rows. -/
  ρ : Type
  /-- Columns. -/
  κ : Type
  /-- Squares. -/
  ι : Type
  /-- Leaves. -/
  L : Type
  [fρ : Fintype ρ]
  [eρ : DecidableEq ρ]
  [fκ : Fintype κ]
  [eκ : DecidableEq κ]
  [fι : Fintype ι]
  [eι : DecidableEq ι]
  [fL : Fintype L]
  [eL : DecidableEq L]
  /-- The diagram. -/
  D : LDiagram d ρ κ ι L

attribute [instance] PackedLDiagram.fρ PackedLDiagram.eρ PackedLDiagram.fκ PackedLDiagram.eκ
  PackedLDiagram.fι PackedLDiagram.eι PackedLDiagram.fL PackedLDiagram.eL

/-- A pinned square diagram together with its finite vertex and square types. -/
structure PackedGDiagram : Type 1 where
  /-- Rows. -/
  ρ : Type
  /-- Columns. -/
  κ : Type
  /-- Squares. -/
  ι : Type
  [fρ : Fintype ρ]
  [eρ : DecidableEq ρ]
  [fκ : Fintype κ]
  [eκ : DecidableEq κ]
  [fι : Fintype ι]
  [eι : DecidableEq ι]
  /-- The diagram. -/
  D : GDiagram ρ κ ι

attribute [instance] PackedGDiagram.fρ PackedGDiagram.eρ PackedGDiagram.fκ PackedGDiagram.eκ
  PackedGDiagram.fι PackedGDiagram.eι

namespace PackedLDiagram

variable {d n : ℕ}

/-- The value of the packed decorated diagram. -/
def evalW (T : PackedLDiagram d) (M : SignHadamard n) (W : Fin d → Fin n → Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  T.D.evalW M W i j

/-- Admissibility of the packed decorated diagram. -/
def Admissible (T : PackedLDiagram d) : Prop := T.D.Admissible

end PackedLDiagram

namespace PackedGDiagram

variable {n : ℕ}

/-- The value of the packed diagram. -/
def eval (G : PackedGDiagram) (M : SignHadamard n) (i j : Fin n) : ℝ := G.D.eval M i j

/-- Admissibility of the packed diagram. -/
def Admissible (G : PackedGDiagram) : Prop := G.D.Admissible

end PackedGDiagram

end
end HadamardRecovery
end
