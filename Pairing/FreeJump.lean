module

public import Pairing.SpanSupport
public import Pairing.SingleSlot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two pointwise inverse equations across an unmarked step -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock

open GibbsTrace
variable {X : Type} {n : ℕ} {R : Pins n X} {s u : Fin (n+1)}
  {x y : X}

theorem free_column (hs : s.val+1 = u.val) (h : R s = none) (h' : R u = none)
    (z : Grid n X) (x : X) :
    backbone R z (u,x) = spike z (u,x) - spike z (s,x) := by
  rcases z with ⟨i,y⟩
  have hu : u ≠ 0 := by intro hz; rw [hz,Fin.val_zero] at hs; omega
  by_cases hi : i = s ∨ i = u
  · have he : i.val + 1 = u.val ↔ i = s := by rw [← hs, Nat.add_right_cancel_iff, Fin.ext_iff]
    have hj : R i = none := hi.elim (fun e => e.symm ▸ h) (fun e => e.symm ▸ h')
    rw [backbone_free _ (by simp [uncut,atPin,hj])]
    by_cases hx : y = x <;> simp [free_entry,hx,diff,step,turn,hu,he,spike,Matrix.one_apply]
  push Not at hi
  have he : backbone R (i,y) (u,x) = 0 := by
    by_contra hc
    have hh := (previous (v := (u,x)) hu hc).2
    change i = u ∨ i.val+1 = u.val at hh
    omega
  simp [he,spike,hi.1,hi.2]

variable [Fintype X] {L A : SqR (Grid n X)} {v : Grid n X}

theorem forward_jump (hs : s.val+1 = u.val) (h : R s = none)
    (he : A = backbone R + L) (ha : A.det ≠ 0) (x : X) (v : Grid n X) :
    A⁻¹ (s,x) v - A⁻¹ (u,x) v = (1 : SqR (Grid n X)) (s,x) v - (L*A⁻¹) (s,x) v := by
  have hw : backbone R * A⁻¹ = 1 - L*A⁻¹ := by
    rw [eq_sub_iff_add_eq,← Matrix.add_mul,← he,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha)]
  rw [← Matrix.sub_apply,← hw,Matrix.mul_apply]
  simp only [backbone_free _ (by simp [uncut,atPin,h] : uncut R s x),free_between _ hs,
    spike,sub_mul,sum_sub_distrib]
  simp

theorem backward_jump (hs : s.val+1 = u.val) (h : R s = none) (h' : R u = none)
    (he : A = backbone R + L) (ha : A.det ≠ 0) (x : X) (v : Grid n X) :
    A⁻¹ v (u,x) - A⁻¹ v (s,x) = (1 : SqR (Grid n X)) v (u,x) - (A⁻¹*L) v (u,x) := by
  have hw : A⁻¹ * backbone R = 1 - A⁻¹ * L := by
    rw [eq_sub_iff_add_eq,← Matrix.mul_add,← he,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha)]
  rw [← Matrix.sub_apply,← hw,Matrix.mul_apply]
  simp only [free_column hs h h',spike,mul_sub,sum_sub_distrib]
  simp

end AH.Wick.Clock
