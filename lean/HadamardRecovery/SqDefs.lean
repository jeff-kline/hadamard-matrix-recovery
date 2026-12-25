module

public import Mathlib
public import HadamardRecovery.GDiagram

/-! Definitions for the squared half of Proposition 1: link data, row components, row
bridges, the test value, and the three surgeries on a diagram. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

namespace GDiagram
variable {ρ κ ι : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

/-- Column occurrence count (a square with a = b = v counts twice). -/
def occCol (D : GDiagram ρ κ ι) (v : κ) : ℕ :=
  ∑ s, ((if D.a s = v then 1 else 0) + (if D.b s = v then 1 else 0))

/-- The columns forming a corner with row `u`. -/
def nbhd (D : GDiagram ρ κ ι) (u : ρ) : Finset κ :=
  Finset.univ.filter (fun v => D.corner u v = true)

/-- Every free row and every free column has parity degree at least 4. -/
def Reduced (D : GDiagram ρ κ ι) : Prop :=
  (∀ u, u ≠ D.pr → 4 ≤ D.pdeg u) ∧ (∀ v, v ≠ D.pc → 4 ≤ D.transpose.pdeg v)

/-- Row graph without square `s0` (one edge xy per square, x ≠ y). -/
def rowAdjExcept (D : GDiagram ρ κ ι) (s0 : ι) (u w : ρ) : Prop :=
  u ≠ w ∧ ∃ s, s ≠ s0 ∧ ((D.x s = u ∧ D.y s = w) ∨ (D.x s = w ∧ D.y s = u))

/-- A component of (row graph minus pr): nonempty, avoids pr, closed and connected. -/
structure IsRowComponent (D : GDiagram ρ κ ι) (Γ : Finset ρ) : Prop where
  nonempty : Γ.Nonempty
  avoid : D.pr ∉ Γ
  closed : ∀ u w s, u ∈ Γ → w ≠ D.pr →
    ((D.x s = u ∧ D.y s = w) ∨ (D.x s = w ∧ D.y s = u)) → w ∈ Γ
  conn : ∀ u ∈ Γ, ∀ w ∈ Γ, Relation.ReflTransGen
    (fun p q => p ∈ Γ ∧ q ∈ Γ ∧ ∃ s, (D.x s = p ∧ D.y s = q) ∨ (D.x s = q ∧ D.y s = p)) u w

/-- Distinct columns of the squares joining `Γ` to pr. -/
def joinCols (D : GDiagram ρ κ ι) (Γ : Finset ρ) : ℕ :=
  (Finset.univ.filter (fun v => ∃ s u, u ∈ Γ ∧
    ((D.x s = D.pr ∧ D.y s = u) ∨ (D.x s = u ∧ D.y s = D.pr)) ∧ (D.a s = v ∨ D.b s = v))).card

/-- Every square at pr is a row bridge with distinct rows and distinct columns. -/
def RowBridgeAt (D : GDiagram ρ κ ι) : Prop := ∀ s, (D.x s = D.pr ∨ D.y s = D.pr) →
  D.x s ≠ D.y s ∧ D.a s ≠ D.b s ∧ ¬ Relation.ReflTransGen (D.rowAdjExcept s) (D.x s) (D.y s)

/-- The quantity compared with 5 in the test bound. -/
def testValue (D : GDiagram ρ κ ι) (Γ : Finset ρ) : ℤ :=
  2 * ((D.occ D.pr : ℤ) + 1 - (D.nbhd D.pr).card) + D.joinCols Γ
    + min 2 ((D.pdeg D.pr : ℤ) - (if D.odd D.pr D.pc then 1 else 0))

/-- Swap the rows and/or the columns of one square. -/
def reorient (D : GDiagram ρ κ ι) (s0 : ι) (swapR swapC : Bool) : GDiagram ρ κ ι where
  pr := D.pr
  pc := D.pc
  x s := if s = s0 ∧ swapR = true then D.y s else D.x s
  y s := if s = s0 ∧ swapR = true then D.x s else D.y s
  a s := if s = s0 ∧ swapC = true then D.b s else D.a s
  b s := if s = s0 ∧ swapC = true then D.a s else D.b s
  corner := D.corner

/-- Local change: (pr,x|a,t),(pr,y|t,b) ↦ (pr,x|a,b),(x,y|t,b); corner (pr,t) removed,
(x,b) added. -/
def localChange (D : GDiagram ρ κ ι) (s1 s2 : ι) (x y : ρ) (a t b : κ) : GDiagram ρ κ ι where
  pr := D.pr
  pc := D.pc
  x s := if s = s1 then D.pr else if s = s2 then x else D.x s
  y s := if s = s1 then x else if s = s2 then y else D.y s
  a s := if s = s1 then a else if s = s2 then t else D.a s
  b s := if s = s1 then b else if s = s2 then b else D.b s
  corner u v := (D.corner u v && !(decide (u = D.pr) && decide (v = t)))
    || (decide (u = x) && decide (v = b))

/-- Delete the leaf row pr and its unique square `s1`; the new pin row is `x`. -/
def leafDelete (D : GDiagram ρ κ ι) (s1 : ι) (x : ρ) (hx : x ≠ D.pr)
    (honly : ∀ s, s ≠ s1 → D.x s ≠ D.pr ∧ D.y s ≠ D.pr) :
    GDiagram {u : ρ // u ≠ D.pr} κ {s : ι // s ≠ s1} where
  pr := ⟨x, hx⟩
  pc := D.pc
  x s := ⟨D.x s.1, (honly s.1 s.2).1⟩
  y s := ⟨D.y s.1, (honly s.1 s.2).2⟩
  a s := D.a s.1
  b s := D.b s.1
  corner u v := D.corner u.1 v

end GDiagram

end
end HadamardRecovery
end
