module

public import Mathlib
public import HadamardRecovery.SqDefs
public import HadamardRecovery.EHelpers

/-! Helpers: per-square terms, splitting off two squares, and the changed squares. -/

@[expose] public section
namespace HadamardRecovery
noncomputable section

variable {ρ κ ι : Type*}

/-- Uses of the corner (u, v) by one square. -/
def LC_t [DecidableEq ρ] [DecidableEq κ] (D : GDiagram ρ κ ι) (u : ρ) (v : κ) (s : ι) : ℕ :=
  (if D.x s = u ∧ D.a s = v then 1 else 0) + (if D.x s = u ∧ D.b s = v then 1 else 0) +
    (if D.y s = u ∧ D.a s = v then 1 else 0) + (if D.y s = u ∧ D.b s = v then 1 else 0)

/-- Occurrences of the row u in one square. -/
def LC_o [DecidableEq ρ] (D : GDiagram ρ κ ι) (u : ρ) (s : ι) : ℕ :=
  (if D.x s = u then 1 else 0) + (if D.y s = u then 1 else 0)

/-- Occurrences of the column v in one square. -/
def LC_oc [DecidableEq κ] (D : GDiagram ρ κ ι) (v : κ) (s : ι) : ℕ :=
  (if D.a s = v then 1 else 0) + (if D.b s = v then 1 else 0)

lemma LC_sum_two [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    (s1 s2 : ι) (h : s1 ≠ s2) (f : ι → M) :
    ∑ s, f s = f s1 + f s2 + ∑ s ∈ (Finset.univ.erase s1).erase s2, f s := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ s1),
    ← Finset.add_sum_erase (Finset.univ.erase s1) f
      (show s2 ∈ Finset.univ.erase s1 by simp [h.symm]), add_assoc]

lemma LC_prod_two [Fintype ι] [DecidableEq ι] {M : Type*} [CommMonoid M]
    (s1 s2 : ι) (h : s1 ≠ s2) (f : ι → M) :
    ∏ s, f s = f s1 * f s2 * ∏ s ∈ (Finset.univ.erase s1).erase s2, f s := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ s1),
    ← Finset.mul_prod_erase (Finset.univ.erase s1) f
      (show s2 ∈ Finset.univ.erase s1 by simp [h.symm]), mul_assoc]

lemma LC_mem_rest [Fintype ι] [DecidableEq ι] {s1 s2 s : ι} (h : s ∈ (Finset.univ.erase s1).erase s2) :
    s ≠ s1 ∧ s ≠ s2 := by
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at h
  exact ⟨h.2, h.1⟩

lemma LC_rows [DecidableEq ι] (D : GDiagram ρ κ ι) (s0 : ι) (swapR swapC : Bool) (s : ι) :
    ((D.reorient s0 swapR swapC).x s = D.x s ∧ (D.reorient s0 swapR swapC).y s = D.y s) ∨
    ((D.reorient s0 swapR swapC).x s = D.y s ∧ (D.reorient s0 swapR swapC).y s = D.x s) := by
  simp only [GDiagram.reorient]
  split_ifs <;> simp

lemma LC_cols [DecidableEq ι] (D : GDiagram ρ κ ι) (s0 : ι) (swapR swapC : Bool) (s : ι) :
    ((D.reorient s0 swapR swapC).a s = D.a s ∧ (D.reorient s0 swapR swapC).b s = D.b s) ∨
    ((D.reorient s0 swapR swapC).a s = D.b s ∧ (D.reorient s0 swapR swapC).b s = D.a s) := by
  simp only [GDiagram.reorient]
  split_ifs <;> simp

lemma LC_uses_reorient [DecidableEq ρ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (D : GDiagram ρ κ ι) (s0 : ι) (swapR swapC : Bool) (u : ρ) (v : κ) :
    (D.reorient s0 swapR swapC).uses u v = D.uses u v := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases LC_rows D s0 swapR swapC s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases LC_cols D s0 swapR swapC s with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4] <;> omega

lemma LC_transpose_odd [DecidableEq ρ] [DecidableEq κ] [Fintype ι]
    (D : GDiagram ρ κ ι) (v : κ) (u : ρ) :
    D.transpose.odd v u = D.odd u v := by
  have h : D.transpose.uses v u = D.uses u v := by
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [GDiagram.transpose, and_comm]
    omega
  unfold GDiagram.odd
  rw [h]

variable [DecidableEq ρ] [DecidableEq κ] [DecidableEq ι]
  (D : GDiagram ρ κ ι) (s1 s2 : ι) (x y : ρ) (a t b : κ)

lemma LC_s1 :
    (D.localChange s1 s2 x y a t b).x s1 = D.pr ∧ (D.localChange s1 s2 x y a t b).y s1 = x ∧
    (D.localChange s1 s2 x y a t b).a s1 = a ∧ (D.localChange s1 s2 x y a t b).b s1 = b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [GDiagram.localChange]

lemma LC_s2 (hs12 : s1 ≠ s2) :
    (D.localChange s1 s2 x y a t b).x s2 = x ∧ (D.localChange s1 s2 x y a t b).y s2 = y ∧
    (D.localChange s1 s2 x y a t b).a s2 = t ∧ (D.localChange s1 s2 x y a t b).b s2 = b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [GDiagram.localChange, hs12.symm]

lemma LC_other (s : ι) (h1 : s ≠ s1) (h2 : s ≠ s2) :
    (D.localChange s1 s2 x y a t b).x s = D.x s ∧ (D.localChange s1 s2 x y a t b).y s = D.y s ∧
    (D.localChange s1 s2 x y a t b).a s = D.a s ∧ (D.localChange s1 s2 x y a t b).b s = D.b s := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [GDiagram.localChange, h1, h2]

lemma LC_corner (u : ρ) (v : κ) :
    (D.localChange s1 s2 x y a t b).corner u v = true ↔
      (D.corner u v = true ∧ ¬(u = D.pr ∧ v = t)) ∨ (u = x ∧ v = b) := by
  simp [GDiagram.localChange]
  tauto

end
end HadamardRecovery
end
