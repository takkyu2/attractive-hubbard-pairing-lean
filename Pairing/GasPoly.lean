module

public import Pairing.GasRim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The directed contrast is affine in each binary occupation -/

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

def Reads (e : J ↪ X) (F : J → C) (c : C) (u : Bits J) (z : X → ℝ) :=
  ∀ j, F j = c → bit (u j) = z (e j)

omit [Fintype J] [AddCommGroup X] in
theorem Reads.value (hr : Reads e F c u z) {j : J} (hj : F j = c) :
    (if u j then τ else 0) = τ * z (e j) := by
  rw [← hr j hj]
  cases u j <;> simp [bit]

omit [Fintype J] in
theorem Reads.edge (hr : Reads e F c u z) {j k : J} (hj : F j = c) (hk : F k = c) :
    (if nextTo δ (e j) (e k) then
      (if u j = false ∧ u k = true then τ else 0) else 0) =
        τ * (bond δ (e j) (e k) * ((1-z (e j))*z (e k))) := by
  rw [← hr j hj,← hr k hk]
  cases u j <;> cases u k <;> by_cases h : nextTo δ (e j) (e k) <;> simp [bond,h,bit]

def grad (δ : I → X) (z : X → ℝ) (x a b : X) :=
  pin x b * (bond δ b a * (1-z a)) - pin x a * (bond δ a b * z b)

theorem drop_self (hd : Simple δ) (x a b : X) :
    bond δ a b * pin x a * pin x b = 0 := by
  by_cases h : a = x
  · by_cases h' : b = x
    · rw [h,h',bond_self hd]; ring
    simp [pin,h']
  simp [pin,h]

theorem affine (hd : Simple δ) (x a b : X) (z : X → ℝ) :
    bond δ a b * ((1-(z a+pin x a))*(z b+pin x b)) -
      bond δ a b * ((1-z a)*z b) = grad δ z x a b := by
  rw [grad,bond_flip δ b a]
  linear_combination -(drop_self hd x a b)

variable [Fintype I]

theorem grad_sum (hd : Simple δ) (hx : Interior e δ F c x) (z : X → ℝ) :
    ∑ j ∈ sites F c, ∑ k ∈ sites F c, grad δ z x (e j) (e k) =
      2*(Fintype.card I:ℝ) - 2*∑ a, z (near δ x a) := by
  have h₁ (j : J) := hx.1.pick fun y => bond δ y (e j) * (1-z (e j))
  have h₂ (k : J) := hx.1.pick fun y => bond δ y (e k) * z (e k)
  simp only [grad,sum_sub_distrib,h₁]
  rw [sum_comm (f := fun j k => pin x (e j) * (bond δ (e j) (e k)*z (e k)))]
  simp only [h₂]
  rw [hx.shell hd (fun y => 1-z y),hx.shell hd z,sum_sub_distrib,sum_const,card_univ,
    dir_card,nsmul_eq_mul]
  push_cast
  ring

end Field
end AH.Census.Group
