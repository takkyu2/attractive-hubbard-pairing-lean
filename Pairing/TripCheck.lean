module

public import Pairing.TripBind
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-leg lower bounds need calibration only along the comparison paths -/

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
local notation "F₂" => pay δ u u' Q Q' x y p s
local notation "Δ₁" => debit F₁ Π₁ K₁
local notation "F₀" => valid δ P P' x y p s
local notation "G₀" => valid δ Q Q' x y p s
local notation "h₁" => Accurate a A δ u η x

omit [Fintype X] in
theorem verify_charge (hu : ∀ b, 0 ≤ u b) (hu' : ∀ b, 0 ≤ u' b)
    (hk : ∀ v, K₁ v ∈ Set.Icc (0:ℝ) 1) (hη : 0 < η) (he : 12*η ≤ 1)
    (hf : G₀ t → F₀ t)
    (hg : G₀ t → h₁ t.2.2.1 ∧ Accurate a' A' δ u' η t.2.1 t.2.2.2)
    (hp : G₀ t → ∀ z, Π₁ ⟨t,z⟩ ≠ 0 → K₁ ⟨t,z⟩ = 1) :
    F₂ t ≤ subtotal Δ₁ t := by
  refine (priced hu hu' hk).floor fun ht => ?_
  have hh := trace ht
  obtain ⟨hc,hd⟩ := hg hh
  refine ⟨(paid hh).trans (paid (hf hh)).symm,?_,hp hh⟩
  rw [timed_total,timing_one hη he hc,timing_one hη he hd,mul_one]

end Passage
end AH.Census.Group.Heat.Motion
