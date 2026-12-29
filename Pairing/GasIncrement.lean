module

public import Pairing.GasPoly
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Adding one particle to a complete shell in a gas bin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Sweep Wick.Clock Sweep.Panel Wire Function

namespace Field

variable {X I J C B ι : Type} [AddCommGroup X]
    {δ : I → X} {e : J ↪ X} {F : J → C} {c : C} {x y : X}
    {u v : Bits J} {ν τ : ℝ}

variable [Fintype J] {z : X → ℝ}

omit [AddCommGroup X] in
theorem quantity (hx : Present e F c x)
    (hr : Reads e F c u z) (hs : Reads e F c v (fun y => z y + pin x y)) :
    number F c v τ - number F c u τ = τ := by
  have h := hx.pick (fun _ => (1:ℝ))
  simp only [mul_one] at h
  rw [number,number,← sum_sub_distrib]
  conv_rhs => rw [← mul_one τ,← h,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hp := (mem_filter.mp hj).2
  rw [hr.value hp,hs.value hp]
  ring

variable [Fintype I]

def charge (δ : I → X) (z : X → ℝ) (x : X) (τ : ℝ) :=
  2 * τ * ∑ a, z (near δ x a)

theorem difference (hd : Simple δ) (hx : Interior e δ F c x)
    (hr : Reads e F c u z) (hs : Reads e F c v (fun y => z y + pin x y)) :
    contrast e δ F c v τ - contrast e δ F c u τ =
      τ * (2*Fintype.card I) - charge δ z x τ := by
  rw [charge,show τ * (2*Fintype.card I) - 2 * τ * ∑ a, z (near δ x a) =
      τ * (2*Fintype.card I - 2*∑ a, z (near δ x a)) by ring,← grad_sum hd hx,
    contrast,contrast,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hp := (mem_filter.mp hj).2
  have hq := (mem_filter.mp hk).2
  rw [hs.edge hp hq,hr.edge hp hq,← mul_sub,affine hd]

theorem increment (hd : Simple δ) (hx : Interior e δ F c x)
    (hr : Reads e F c u z) (hs : Reads e F c v (fun y => z y + pin x y)) :
    gas e δ F c v ν τ - gas e δ F c u ν τ =
      (ν-2*Fintype.card I)*τ - charge δ z x τ := by
  rw [gas,gas,add_sub_add_comm,← mul_sub,quantity hx.1 hr hs,difference hd hx hr hs]
  ring

end Field
end AH.Census.Group
