module

public import Pairing.PairChannel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # A discrete localization inequality for the repulsive hard-core form -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Split
open GibbsTrace Effective Tensor Copy

variable {X Y : Type} [Fintype X] [Fintype Y]
  {C : Iso X Y} {f : Y → X} {p q : X → ℝ} {A : Op X}

def bend (p q : X → ℝ) (x y : X) := (p x - p y)^2 + (q x - q y)^2
def pop (A : Op X) (β : ℝ) (x : X) := ev A β (pair x x)

theorem pop_nn (ha : A.IsSymm) (β : ℝ) (x : X) : 0 ≤ pop A β x := ev_square ha β _

theorem grad_expand (p : X → ℝ) (x y : X) :
    grad p x y = p x ^2 • pair x x + p y ^2 • pair y y -
      (p x*p y) • (pair x y + pair y x) := by
  simp only [grad,pair,transpose_sub,transpose_smul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  module

theorem ims (h : ∀ x, (p x)^2 + (q x)^2 = 1) (x y : X) :
    grad p x y + grad q x y = pairGrad x y +
      (bend p q x y / 2) • (pair x y + pair y x) := by
  rw [grad_expand,grad_expand,pairGrad_eq]
  have he : bend p q x y / 2 = 1 - (p x * p y + q x * q y) := by
    unfold bend
    linarith only [h x,h y]
  rw [he,← add_sub_add_comm,add_add_add_comm,← add_smul,← add_smul,h,h,one_smul,one_smul]
  module

variable (ha : A.IsSymm) (β : ℝ)
include ha

theorem grad_nn (p : X → ℝ) (x y : X) : 0 ≤ ev A β (grad p x y) := ev_square ha β _

theorem cross_cap (x y : X) : ev A β (pair x y + pair y x) ≤ pop A β x + pop A β y := by
  have h : 0 ≤ ev A β (pairGrad x y) := ev_square ha β _
  rw [pairGrad_eq,ev_sub,ev_add] at h
  exact sub_nonneg.mp h

theorem partition_bond (hc : Divider f p q C) (hu : ∀ x, (p x)^2+(q x)^2 = 1)
    {x y : X} (he : x ≠ y) {v : ℝ} (hv : 1 ≤ v) (hv' : v ≤ 2) :
    ev A β (grad p x y) - bend p q x y * (pop A β x + pop A β y) ≤
      v * (ev A β (pairEnergy x y) - ev A β (front C (pairEnergy x y))) := by
  have hk := congrArg (ev A β) (ims hu x y)
  simp only [ev_add,ev_smul] at hk
  have hq : (q x*q y)^2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_mul (show (q x)^2 ≤ 1 by linarith only [hu x,sq_nonneg (p x)])
      (show (q y)^2 ≤ 1 by linarith only [hu y,sq_nonneg (p y)]) (sq_nonneg _) zero_le_one).trans
      (by norm_num)
  have hn : 0 ≤ bend p q x y := by unfold bend; positivity
  have ht := mul_le_mul_of_nonneg_right hq (count_nonneg ha β x y)
  have hs := mul_le_mul_of_nonneg_left (cross_cap ha β x y) hn
  rw [ev_add] at hs
  rw [pairEnergy,map_add,map_add,hc.gradient_outer,hc.both_outer he]
  simp only [ev_add,ev_smul]
  have hv0 := zero_le_one.trans hv
  have hg := mul_le_mul_of_nonneg_right hv (grad_nn ha β p x y)
  have hw := mul_le_mul_of_nonneg_right hv' (mul_nonneg hn
    (add_nonneg (pop_nn ha β x) (pop_nn ha β y)))
  linarith only [hg,hw,mul_le_mul_of_nonneg_left ht hv0,mul_le_mul_of_nonneg_left hs hv0,
    congrArg (v * ·) hk]

end AH.Split
