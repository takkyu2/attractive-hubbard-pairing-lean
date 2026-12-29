module

public import Pairing.HopExpansion
public import Pairing.Needle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A single neutral interval or two intervals of opposite charge -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

inductive Piece where
  | quiet (n : ℕ) (p : Bool)
  | move {m n : ℕ} (H : Matrix (Fin (m+1)) (Fin (n+1)) ℝ)

namespace Piece

def Port : Piece → Type
  | quiet n _ => Fin (n+1)
  | @move m n _ => Joined m n

instance instFintype (p : Piece) : Fintype p.Port := by
  cases p <;> unfold Port <;> infer_instance

instance instDec (p : Piece) : DecidableEq p.Port := by
  cases p <;> unfold Port <;> infer_instance

def core : (p : Piece) → SqR p.Port
  | quiet n u => segment n u
  | move H => unitMove H

def volume : Piece → ℝ
  | quiet _ _ => 1
  | move H => overlap H

def regular (r : ℝ) : Piece → Prop
  | quiet _ _ => True
  | move H => (∀ i j, 0 ≤ H i j) ∧ 0 < overlap H ∧ safeBack H ∧ 1 ≤ r^2 * overlap H

def charged : Piece → Bool
  | quiet _ _ => false
  | move _ => true

def full : Piece → Bool
  | quiet _ u => u
  | move _ => false

def internal : (p : Piece) → p.Port → Prop
  | quiet _ _, _ => True
  | @move _ n _, (Sum.inr j) => j ≠ Fin.last n
  | move _, (Sum.inl _) => True

def shortage : (p : Piece) → p.Port → Bool
  | move _, (Sum.inr _) => true
  | _, _ => false

def excess : (p : Piece) → p.Port → Bool
  | move _, (Sum.inl _) => true
  | _, _ => false

variable {r : ℝ} {p : Piece}

theorem abs_det (h : regular r p) : |p.core.det| = p.volume ∧ 0 < p.volume := by
  cases p with
  | quiet n u => exact ⟨segment_det _ _,one_pos⟩
  | move H =>
    change |(unitMove H).det| = overlap H ∧ 0 < overlap H
    rw [move_det,abs_of_pos h.2.1]
    exact ⟨rfl,h.2.1⟩

theorem nz (h : regular r p) : p.core.det ≠ 0 :=
  abs_pos.mp ((abs_det h).1.symm ▸ (abs_det h).2)

theorem inv_bound (_hr : 1 ≤ r) (h : regular r p)
    (i j : p.Port) (hj : p.internal j) :
    |p.core⁻¹ i j| ≤ if p.shortage i ∧ p.excess j then r^2 else 1 := by
  cases p with
  | quiet n u =>
    change |(segment n u)⁻¹ i j| ≤ 1
    rw [segment_inv]
    exact kernel_bound u i j
  | @move m n H =>
    obtain ⟨hh,hp,hu,hl⟩ := h
    change |(unitMove H)⁻¹ i j| ≤ _
    change Joined m n at i j
    cases j with
    | inl j =>
      cases i with
      | inl i => exact left_bound H hh hp _ _
      | inr i =>
        simp only [shortage,excess,and_self,ite_true]
        rw [arm H hp,abs_of_pos (by positivity)]
        exact (div_le_iff₀ hp).mpr hl
    | inr j =>
      change j ≠ Fin.last n at hj
      simp only [excess,Bool.false_eq_true,and_false,ite_false]
      revert hj
      refine Fin.lastCases (fun e => (e rfl).elim) (fun k _ => ?_) j
      cases i with
      | inl i => exact hu.bound hh hp i k
      | inr i => exact right_bound H hh hp i k

end Piece
end AH.Wick.Clock
