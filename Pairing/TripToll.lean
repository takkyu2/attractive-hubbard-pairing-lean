module

public import Pairing.TripBind
public import Pairing.TripAdjust
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical intensity of two legs and their total single-site contribution to the logarithm -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

variable {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {a : Dial n X J} {a' : Dial n X J'}
    {w : Word B I} {w' : Word C I}

variable {t : Trip X B C I} {v : Route X I A A'} {K₁ : Route X I A A' → ℝ}
local notation "Π₁" => timed a a' A A' δ x
local notation "F₁" => pay δ u u' P P' x y p s
local notation "Δ₁" => debit F₁ Π₁ K₁
local notation "h₁" => Accurate a A δ u η x

def toll (a : Dial n X J) (a' : Dial n X J') (A : B → Bin n) (A' : C → Bin n)
    (δ : I → X) (u : B → ℝ) (u' : C → ℝ) (x : X) (v : Route X I A A') :=
  adjustment a A δ u x v.1.2.2.1 + adjustment a' A' δ u' v.1.2.1 v.1.2.2.2

def product (a : Dial n X J) (a' : Dial n X J') (A : B → Bin n) (A' : C → Bin n)
    (δ : I → X) (x : X) (v : Route X I A A') :=
  pulses a A δ x v.1.2.2.1 v.2.1 * pulses a' A' δ v.1.2.1 v.1.2.2.2 v.2.2

local notation "D₁" => toll a a' A A' δ u u' x v
local notation "d₀" => (Fintype.card I:ℝ)

omit [Fintype X]

omit [Fintype I] in
theorem toll_le (hη : 0 < η) (he : 12*η ≤ 1)
    (ha : h₁ v.1.2.2.1) (hb : Accurate a' A' δ u' η v.1.2.1 v.1.2.2.2) :
    |D₁| ≤ ((jumps univ v.1.2.2.1:ℝ) + jumps univ v.1.2.2.2) * (12*η) := by
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (adjust_le hη he ha) (adjust_le hη he hb))

theorem exchange (hη : 0 < η) (he : 12*η ≤ 1)
    (ha : h₁ v.1.2.2.1) (hb : Accurate a' A' δ u' η v.1.2.1 v.1.2.2.2)
    (hv : Δ₁ v ≠ 0) (ν : ℝ) :
    Δ₁ v * Real.exp (ν*((∑ b, u b)+(∑ b, u' b))+D₁) =
      product a a' A A' δ x v * K₁ v *
        Real.exp ((ν-2*d₀)*((∑ b, u b)+(∑ b, u' b))) := by
  obtain ⟨hh,hz,hz',_⟩ := booked hv
  have hr := single_law hη he ha hz
  have hs := single_law hη he hb hz'
  unfold debit product timed toll
  rw [paid hh,show (ν-2*d₀)*((∑ b, u b)+(∑ b, u' b)) =
    ν*((∑ b, u b)+(∑ b, u' b))+(-(2*d₀)*(∑ b, u b)+ -(2*d₀)*(∑ b, u' b)) by ring]
  simp only [Real.exp_add]
  linear_combination
    (K₁ v*Real.exp (ν*((∑ b, u b)+(∑ b, u' b)))*
      (law (fun _ => 1) u' v.1.2.2.2 * timing a' A' δ v.1.2.1 v.1.2.2.2 v.2.2 *
        Real.exp (adjustment a' A' δ u' v.1.2.1 v.1.2.2.2))) * hr +
    (K₁ v*Real.exp (ν*((∑ b, u b)+(∑ b, u' b)))*
      (Real.exp (-(2*d₀)*(∑ b, u b))*pulses a A δ x v.1.2.2.1 v.2.1)) * hs

end Passage
end AH.Census.Group.Heat.Motion
