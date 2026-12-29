module

public import Pairing.LocalRotation
public import Pairing.Reservoir
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Testing errors with an arbitrary even operator in a local region -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Rotation

variable {X : Type} [Fintype X] {A B C T : Op X} {r s β ρ : ℝ}

def Preserves (A : Op X) := ∀ x, Commute (mismatch x) A

theorem Preserves.transp (h : Preserves A) : Preserves Aᵀ := by
  intro x
  have e := congrArg Matrix.transpose (h x).eq
  rw [transpose_mul,transpose_mul,mismatch_t] at e
  exact e.symm

theorem ev_abs (ht : T.IsSymm) (h : Bound A r) (β : ℝ) : |ev T β A| ≤ r := by
  have e := ev_bound ht h.neg β
  simp only [ev, Matrix.mul_neg, trace_neg] at e
  exact abs_le.mpr ⟨neg_le.mp e,ev_bound ht h β⟩

theorem bnd_ad (h : Bound A r) (k : Bound B s) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Bound (ad A B) (2*r*s) :=
  ((h.mul k hr hs).sub (k.mul h hs hr)).mono (by linarith only)

theorem mm_comm (x y : X) : Commute (mismatch x) (mismatch y) := by
  have h (s : Bool) := even_num s y x
  rw [mismatch_expand false y]
  exact ((h _).add_right (h _)).sub_right (((h _).mul_right (h _)).add_right
    ((h _).mul_right (h _)))

structure Rare (T : Op X) (β ρ : ℝ) : Prop where
  sym : T.IsSymm
  small : ∀ x, rms T β (mismatch x) ≤ ρ

namespace Rare
variable (h : Rare T β ρ)
include h

theorem nn [Nonempty X] : 0 ≤ ρ :=
  (rms_nonneg ..).trans (h.small (Classical.arbitrary X))

theorem left (x : X) (hb : Bound B r) (hr : 0 ≤ r) :
    |ev T β (mismatch x * B)| ≤ ρ*r := by
  have e := rms_CS h.sym β (mismatch x) B
  rw [mismatch_t] at e
  exact e.trans (mul_le_mul (h.small x) (rms_bound h.sym β hb hr) (rms_nonneg ..)
    ((rms_nonneg ..).trans (h.small x)))

theorem right (x : X) (hb : Bound B r) (hr : 0 ≤ r) :
    |ev T β (B * mismatch x)| ≤ ρ*r := by
  rw [← ev_t h.sym,transpose_mul,mismatch_t]
  exact h.left x hb.transp hr

theorem both (x y : X) (hb : Bound B r) (hr : 0 ≤ r) :
    |ev T β (mismatch x * B * mismatch y)| ≤ ρ^2*r := by
  have e := rms_CS h.sym β (mismatch x) (B * mismatch y)
  rw [mismatch_t,← mul_assoc] at e
  have hd : 0 ≤ ρ := (rms_nonneg ..).trans (h.small x)
  refine (e.trans (mul_le_mul (h.small x) ((rms_mul h.sym β hb hr _).trans
    (mul_le_mul_of_nonneg_left (h.small y) hr)) (rms_nonneg ..) hd)).trans_eq ?_
  ring

theorem odd {x : X} (ho : OddAt x B) (hb : Bound B r) (hr : 0 ≤ r) :
    |ev T β B| ≤ 2*ρ*r := by
  conv_lhs => arg 1; arg 3; rw [← ho]
  rw [ev_add]
  exact ((abs_add_le ..).trans (add_le_add (h.left x hb hr) (h.right x hb hr))).trans_eq
    (by ring)

theorem test_left (x : X) (hp : Preserves A)
    (ha : Bound A s) (hs : 0 ≤ s) (hb : Bound B r) (hr : 0 ≤ r) :
    |ev T β (A * (mismatch x * B))| ≤ ρ*(s*r) := by
  rw [← mul_assoc,← (hp x).eq,mul_assoc]
  exact h.left x (ha.mul hb hs hr) (mul_nonneg hs hr)

theorem test_right (x : X) (ha : Bound A s) (hs : 0 ≤ s) (hb : Bound B r) (hr : 0 ≤ r) :
    |ev T β (A * (B * mismatch x))| ≤ ρ*(s*r) := by
  rw [← mul_assoc]
  exact h.right x (ha.mul hb hs hr) (mul_nonneg hs hr)

theorem test_two (x y : X) (hp : Preserves A)
    (ha : Bound A s) (hs : 0 ≤ s) (hb : Bound B r) (hr : 0 ≤ r) :
    |ev T β (A * (mismatch x * B * mismatch y))| ≤ ρ^2*(s*r) := by
  rw [← mul_assoc,← mul_assoc,← (hp x).eq,mul_assoc (mismatch x) A B]
  exact h.both x y (ha.mul hb hs hr) (mul_nonneg hs hr)

end Rare
end AH.Effective
