module

public import Mathlib
public import HadamardRecovery.Diagram
public import HadamardRecovery.Pattern

/-! Pinned square diagrams over arbitrary finite vertex and square types, with the two
vertex reductions. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {n : ℕ}

/-- A pinned square diagram over arbitrary finite vertex and square types. -/
structure GDiagram (ρ κ ι : Type*) where
  pr : ρ
  pc : κ
  x : ι → ρ
  y : ι → ρ
  a : ι → κ
  b : ι → κ
  corner : ρ → κ → Bool

namespace GDiagram
variable {ρ κ ι : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

def eval (D : GDiagram ρ κ ι) (M : SignHadamard n) (i j : Fin n) : ℝ :=
  (∑ σ : ρ → Fin n, ∑ τ : κ → Fin n,
      if σ D.pr = i ∧ τ D.pc = j then
        ∏ s, squareSign M (σ (D.x s)) (σ (D.y s)) (τ (D.a s)) (τ (D.b s)) else 0)
    / (n : ℝ) ^ Fintype.card ι

/-- Number of uses of corner (u, v), with multiplicity, over all squares. -/
def uses (D : GDiagram ρ κ ι) (u : ρ) (v : κ) : ℕ :=
  ∑ s, ((if D.x s = u ∧ D.a s = v then 1 else 0) + (if D.x s = u ∧ D.b s = v then 1 else 0) +
        (if D.y s = u ∧ D.a s = v then 1 else 0) + (if D.y s = u ∧ D.b s = v then 1 else 0))

/-- Edge of the link at row `u`: an occurrence of `u` in a square with columns `p, q`. -/
def rowLinkAdj (D : GDiagram ρ κ ι) (u : ρ) (p q : κ) : Prop :=
  ∃ s, (D.x s = u ∨ D.y s = u) ∧ ((D.a s = p ∧ D.b s = q) ∨ (D.a s = q ∧ D.b s = p))

/-- Edge of the link at column `v`. -/
def colLinkAdj (D : GDiagram ρ κ ι) (v : κ) (u w : ρ) : Prop :=
  ∃ s, (D.a s = v ∨ D.b s = v) ∧ ((D.x s = u ∧ D.y s = w) ∨ (D.x s = w ∧ D.y s = u))

/-- Adjacency in the bipartite graph of corners. -/
def cornerAdj (D : GDiagram ρ κ ι) : ρ ⊕ κ → ρ ⊕ κ → Prop
  | Sum.inl u, Sum.inr v => D.corner u v = true
  | Sum.inr v, Sum.inl u => D.corner u v = true
  | _, _ => False

/-- Admissibility: the pin is a corner, squares use corners, and the corner graph and all
vertex links are connected. -/
structure Admissible (D : GDiagram ρ κ ι) : Prop where
  pin_corner : D.corner D.pr D.pc = true
  sq_corners : ∀ s, D.corner (D.x s) (D.a s) = true ∧ D.corner (D.x s) (D.b s) = true ∧
                    D.corner (D.y s) (D.a s) = true ∧ D.corner (D.y s) (D.b s) = true
  corner_conn : ∀ p q, Relation.ReflTransGen D.cornerAdj p q
  row_link_conn : ∀ u p q, D.corner u p = true → D.corner u q = true →
    Relation.ReflTransGen (D.rowLinkAdj u) p q
  col_link_conn : ∀ v u w, D.corner u v = true → D.corner w v = true →
    Relation.ReflTransGen (D.colLinkAdj v) u w

/-- Rows and columns exchanged. -/
def transpose (D : GDiagram ρ κ ι) : GDiagram κ ρ ι where
  pr := D.pc
  pc := D.pr
  x := D.a
  y := D.b
  a := D.x
  b := D.y
  corner := fun v u => D.corner u v

/-- Corner (u, v) is used an odd number of times. -/
def odd (D : GDiagram ρ κ ι) (u : ρ) (v : κ) : Bool := decide (D.uses u v % 2 = 1)

/-- Row parity degree. -/
def pdeg (D : GDiagram ρ κ ι) (u : ρ) : ℕ := (Finset.univ.filter (fun v => D.odd u v = true)).card

/-- Row occurrence count (a square with x = y = u counts twice). -/
def occ (D : GDiagram ρ κ ι) (u : ρ) : ℕ :=
  ∑ s, ((if D.x s = u then 1 else 0) + (if D.y s = u then 1 else 0))

/-- Parity pattern on the free vertices. -/
def pattern (D : GDiagram ρ κ ι) : Pattern {u : ρ // u ≠ D.pr} {v : κ // v ≠ D.pc} where
  odd u v := D.odd u.1 v.1
  oddPinRow v := D.odd D.pr v.1
  oddPinCol u := D.odd u.1 D.pc
  oddPin := D.odd D.pr D.pc

/-- Send `x` to `y` and fix every other element, landing in the complement of `x`. -/
def collapse {α : Type*} [DecidableEq α] (x y : α) (hxy : y ≠ x) (u : α) : {u : α // u ≠ x} :=
  if h : u = x then ⟨y, hxy⟩ else ⟨u, h⟩

/-- R1: identify column `b` with column `a`. -/
def avgRow (D : GDiagram ρ κ ι) (a b : κ) (hab : a ≠ b) (hb : b ≠ D.pc) :
    GDiagram ρ {v : κ // v ≠ b} ι where
  pr := D.pr
  pc := ⟨D.pc, hb.symm⟩
  x := D.x
  y := D.y
  a := collapse b a hab ∘ D.a
  b := collapse b a hab ∘ D.b
  corner u v' := D.corner u v'.1 || (decide (v'.1 = a) && D.corner u b)

/-- R2: merge row `x` into row `y` and erase square `s0`. -/
def mergeRow (D : GDiagram ρ κ ι) (x y : ρ) (hxy : y ≠ x) (hx : D.pr ≠ x) (s0 : ι) :
    GDiagram {u : ρ // u ≠ x} κ {s : ι // s ≠ s0} where
  pr := ⟨D.pr, hx⟩
  pc := D.pc
  x := collapse x y hxy ∘ D.x ∘ Subtype.val
  y := collapse x y hxy ∘ D.y ∘ Subtype.val
  a := D.a ∘ Subtype.val
  b := D.b ∘ Subtype.val
  corner u' v := D.corner u'.1 v || (decide (u'.1 = y) && D.corner x v)

end GDiagram

/-- The `Fin` diagram as a `GDiagram` with pins 0. -/
def Diagram.toG (D : Diagram) : GDiagram (Fin (D.r + 1)) (Fin (D.c + 1)) (Fin D.k) where
  pr := 0
  pc := 0
  x := D.x
  y := D.y
  a := D.a
  b := D.b
  corner := D.corner

end
end HadamardRecovery
end
