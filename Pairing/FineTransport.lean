module

public import Pairing.FiniteWalk
public import Pairing.SingleStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A local estimate for both arguments of the inverse -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep

open Wick.Clock GibbsTrace
variable {X : Type} [Fintype X] {n d : ℕ} {R : Pins n X}
  {A L : SqR (Grid n X)} {b C c D : ℝ} {F H : Fin (n+1) → Prop}
  {s u s₀ u₀ : Fin (n+1)}

structure Transport (A L : SqR (Grid n X)) (R : Pins n X)
    (F H : Fin (n+1) → Prop) (d : ℕ) (b c : ℝ) : Prop where
  timed : Timed R L
  shape : A = backbone R + L
  regular : A.det ≠ 0
  left : Short F d
  right : Short H d
  free₁ : ∀ i, F i → R i = none
  free₂ : ∀ j, H j → R j = none
  nn : 0 ≤ b
  nonneg : 0 ≤ c
  gate : ∀ i j, |L i j| ≤ b
  overlap : ∀ i j, F i → H j → i = j → 1 ≤ c

def within (F H : Fin (n+1) → Prop) (G : SqR (Grid n X)) (C : ℝ) :=
  ∀ i j, F i → H j → ∀ x y, |G (i,x) (j,y)| ≤ C

variable (h : Transport A L R F H d b c)
include h

theorem Transport.one (i j : Fin (n+1)) (hi : F i) (hj : H j) (x y : X) :
    |(1 : SqR (Grid n X)) (i,x) (j,y)| ≤ c := by
  rw [Matrix.one_apply]
  split
  · rename_i he
    rw [abs_one]
    exact h.overlap i j hi hj (congrArg Prod.fst he)
  rw [abs_zero]
  exact h.nonneg

theorem Transport.move (hl : within F H A⁻¹ C) (hc : 0 ≤ C) (hs : F s) (hu : H u)
    (hs₀ : F s₀) (hu₀ : H u₀) (x y : X) :
    |A⁻¹ (s,x) (u,y)| ≤ |A⁻¹ (s₀,x) (u₀,y)| + 2*d*(c + b*C) := by
  have hn := add_nonneg h.nonneg (mul_nonneg h.nn hc)
  have hm : |A⁻¹ (s,x) (u,y) - A⁻¹ (s₀,x) (u,y)| ≤ d*(c+b*C) := by
    refine h.left.bound (f := fun i => A⁻¹ (i,x) (u,y)) hn ?_ s s₀ hs hs₀
    intro i j hi _ e
    rw [forward_jump e (h.free₁ i hi) h.shape h.regular]
    exact (abs_sub _ _).trans (add_le_add (h.one i u hi hu x y)
      (h.timed.first h.nn hc h.gate (fun z => hl i u hi hu z y) x))
  have hn' : |A⁻¹ (s₀,x) (u,y) - A⁻¹ (s₀,x) (u₀,y)| ≤ d*(c+b*C) := by
    refine h.right.bound (f := fun i => A⁻¹ (s₀,x) (i,y)) hn ?_ u u₀ hu hu₀
    intro i j hi hj e
    rw [abs_sub_comm,backward_jump e (h.free₂ i hi) (h.free₂ j hj) h.shape h.regular]
    exact (abs_sub _ _).trans (add_le_add (h.one s₀ j hs₀ hj x y)
      (h.timed.second h.nn hc h.gate (fun z => hl s₀ j hs₀ hj x z) y))
  have hv := (abs_sub_le _ (A⁻¹ (s₀,x) (u,y)) _).trans (add_le_add hm hn')
  linarith only [hv,abs_sub_abs_le_abs_sub (A⁻¹ (s,x) (u,y)) (A⁻¹ (s₀,x) (u₀,y))]

end AH.Sweep
