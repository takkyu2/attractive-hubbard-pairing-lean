module

public import Pairing.Tile
public import Pairing.Backtrack
import Mathlib.Tactic.Positivity

/-! # Connectivity and signs of free lines between residual hops -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

namespace Piece

def inOrder (q : Prop) : (p : Piece) → p.Port → p.Port → Prop
  | quiet n u, i,j => ∃ a b : Fin n, i = a.castSucc ∧ j = active u b ∧ (a ≤ b ↔ q)
  | move _, _, _ => False

theorem inOrder_eval (q : Prop) [Decidable q] (p : Piece) (i j : p.Port)
    (h : inOrder q p i j) :
    p.core⁻¹ i j = (if q then (1:ℝ) else 0) - (if p.full then 0 else 1) := by
  cases p with
  | move _ => exact False.elim h
  | quiet n u =>
    obtain ⟨a,b,rfl,rfl,he⟩ := h
    change (segment n u)⁻¹ a.castSucc (active u b) = _
    rw [segment_inv,kernel_active,show (if a ≤ b then (1:ℝ) else 0) = (if q then 1 else 0) by simp [he]]
    rfl

end Piece

variable {σ : Type} (P : σ → Piece)

abbrev Ports := (s : σ) × (P s).Port

def sync (z w : Ports P) (q : Prop) :=
  ∀ (s : σ) (u v : (P s).Port), z = ⟨s,u⟩ → w = ⟨s,v⟩ → (P s).inOrder q u v

variable [Fintype σ] [LinearOrder σ]

def basic := blockDiagonal' (fun i => (P i).core)

variable {r : ℝ} (hp : ∀ i, Piece.regular r (P i))

include hp

theorem basic_abs : |(basic P).det| = ∏ i, (P i).volume := by
  rw [basic,joint_det,Finset.abs_prod]
  exact prod_congr rfl (fun i _ => (Piece.abs_det (hp i)).1)

theorem basic_nz : (basic P).det ≠ 0 := by
  rw [← abs_pos,basic_abs P hp]
  exact prod_pos (fun i _ => (Piece.abs_det (hp i)).2)

theorem cross_zero (z w : Ports P) (h : z.1 ≠ w.1) : (basic P)⁻¹ z w = 0 := by
  rw [basic,joint_inverse _ (fun i => Piece.nz (hp i))]
  exact Matrix.blockDiagonal'_apply_ne (fun s => (P s).core⁻¹) (k := z.1) (k' := w.1) z.2 w.2 h

theorem cross_bound (hr : 1 ≤ r) (z w : Ports P) (hi : (P w.1).internal w.2) :
    |(basic P)⁻¹ z w| ≤ if (P z.1).shortage z.2 ∧ (P w.1).excess w.2 then r^2 else 1 := by
  by_cases hz : z.1 = w.1
  · obtain ⟨a,i⟩ := z
    obtain ⟨b,j⟩ := w
    change a = b at hz
    subst b
    rw [basic,joint_inverse _ (fun s => Piece.nz (hp s)),blockDiagonal'_apply_eq]
    exact Piece.inv_bound hr (hp a) i j hi
  rw [cross_zero P hp z w hz,abs_zero]
  split <;> positivity

theorem cross_line (z w : Ports P) (q : Prop) [Decidable q] (hs : sync P z w q) :
    (basic P)⁻¹ z w = if z.1 = w.1 then
      (if q then (1:ℝ) else 0) - (if (P z.1).full then 0 else 1) else 0 := by
  by_cases hz : z.1 = w.1
  · rw [ite_eq_left hz]
    obtain ⟨a,i⟩ := z
    obtain ⟨b,j⟩ := w
    change a = b at hz
    subst b
    rw [basic,joint_inverse _ (fun s => Piece.nz (hp s)),blockDiagonal'_apply_eq]
    exact Piece.inOrder_eval q (P a) i j (hs a i j rfl rfl)
  rw [ite_eq_right hz,cross_zero P hp z w hz]

end AH.Wick.Clock
