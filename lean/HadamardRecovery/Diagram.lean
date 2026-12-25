module

public import Mathlib
public import HadamardRecovery.Pattern

/-! Pinned square diagrams, their values, parity patterns and admissibility. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

/-- A pinned square diagram. Row vertices `Fin (r+1)`, column vertices `Fin (c+1)`;
vertex 0 on each axis is the pin. Square `s` is `(x s, y s | a s, b s)`. -/
structure Diagram where
  r : ℕ
  c : ℕ
  k : ℕ
  x : Fin k → Fin (r + 1)
  y : Fin k → Fin (r + 1)
  a : Fin k → Fin (c + 1)
  b : Fin k → Fin (c + 1)
  corner : Fin (r + 1) → Fin (c + 1) → Bool

namespace Diagram

variable {n : ℕ}

def eval (D : Diagram) (M : SignHadamard n) (i j : Fin n) : ℝ :=
  (∑ σ : Fin D.r → Fin n, ∑ τ : Fin D.c → Fin n,
      ∏ s, squareSign M ((Fin.cons i σ : Fin (D.r + 1) → Fin n) (D.x s))
                        ((Fin.cons i σ : Fin (D.r + 1) → Fin n) (D.y s))
                        ((Fin.cons j τ : Fin (D.c + 1) → Fin n) (D.a s))
                        ((Fin.cons j τ : Fin (D.c + 1) → Fin n) (D.b s)))
    / (n : ℝ) ^ D.k

/-- Number of uses of corner (u, v), with multiplicity, over all squares. -/
def uses (D : Diagram) (u : Fin (D.r + 1)) (v : Fin (D.c + 1)) : ℕ :=
  ∑ s, ((if D.x s = u ∧ D.a s = v then 1 else 0) + (if D.x s = u ∧ D.b s = v then 1 else 0) +
        (if D.y s = u ∧ D.a s = v then 1 else 0) + (if D.y s = u ∧ D.b s = v then 1 else 0))

def pattern (D : Diagram) : Pattern (Fin D.r) (Fin D.c) where
  odd x a := decide (D.uses x.succ a.succ % 2 = 1)
  oddPinRow a := decide (D.uses 0 a.succ % 2 = 1)
  oddPinCol x := decide (D.uses x.succ 0 % 2 = 1)
  oddPin := decide (D.uses 0 0 % 2 = 1)

/-- Edge of the link at row `u`: an occurrence of `u` in a square with columns `p, q`. -/
def rowLinkAdj (D : Diagram) (u : Fin (D.r + 1)) (p q : Fin (D.c + 1)) : Prop :=
  ∃ s, (D.x s = u ∨ D.y s = u) ∧ ((D.a s = p ∧ D.b s = q) ∨ (D.a s = q ∧ D.b s = p))

/-- Edge of the link at column `v`. -/
def colLinkAdj (D : Diagram) (v : Fin (D.c + 1)) (u w : Fin (D.r + 1)) : Prop :=
  ∃ s, (D.a s = v ∨ D.b s = v) ∧ ((D.x s = u ∧ D.y s = w) ∨ (D.x s = w ∧ D.y s = u))

/-- Adjacency in the bipartite graph of corners. -/
def cornerAdj (D : Diagram) : Fin (D.r + 1) ⊕ Fin (D.c + 1) → Fin (D.r + 1) ⊕ Fin (D.c + 1) → Prop
  | Sum.inl u, Sum.inr v => D.corner u v = true
  | Sum.inr v, Sum.inl u => D.corner u v = true
  | _, _ => False

/-- Admissibility: the pin is a corner, squares use corners, and the corner graph and all
vertex links are connected. -/
structure Admissible (D : Diagram) : Prop where
  pin_corner : D.corner 0 0 = true
  sq_corners : ∀ s, D.corner (D.x s) (D.a s) = true ∧ D.corner (D.x s) (D.b s) = true ∧
                    D.corner (D.y s) (D.a s) = true ∧ D.corner (D.y s) (D.b s) = true
  corner_conn : ∀ p q, Relation.ReflTransGen D.cornerAdj p q
  row_link_conn : ∀ u p q, D.corner u p = true → D.corner u q = true →
    Relation.ReflTransGen (D.rowLinkAdj u) p q
  col_link_conn : ∀ v u w, D.corner u v = true → D.corner w v = true →
    Relation.ReflTransGen (D.colLinkAdj v) u w

/-- Rows and columns exchanged. -/
def transpose (D : Diagram) : Diagram where
  r := D.c
  c := D.r
  k := D.k
  x := D.a
  y := D.b
  a := D.x
  b := D.y
  corner := fun v u => D.corner u v

end Diagram

end
end HadamardRecovery
end
