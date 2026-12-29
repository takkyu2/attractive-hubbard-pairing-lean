module

public import Pairing.ContactRing
public import Pairing.ContactUpper
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Planar contact estimate for a fixed family of occupied paths -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
open Stopping

variable {D : Finset (Log B I)} {S T : Finset B} {w : Word B I}
  {𝒮 : Finset (Finset B)} {F : Finset B → Word B I → Prop}

variable {A : Type} [Fintype A] (window : A → Finset B) (site : A → X) (dues : A → ℝ)
local notation "d₁" => Fintype.card I
local notation "α₀" => floorMass I
variable {K M : ℝ} {m : ℕ}

variable (danger : Finset B → X → Prop)

def encounter (δ : I → X) (S : Finset B) (w : Word B I) :=
  danger S (walked δ S w)

omit [Fintype B] [Fintype I] in
theorem encounter_local (δ : I → X) : Stopping.Local (encounter danger δ) := by
  intro S w w' he h
  have e : walked δ S w = walked δ S w' :=
    sum_congr rfl fun b hb => congrArg _ (he _ hb)
  show danger S (walked δ S w')
  rw [← e]
  exact h

local notation "a₀" => nearMass I (K+1)
local notation "R₀" => returns window site dues δ (drift p) u

theorem planar_contact (h₂ : d₁ = 2) (hp : ∀ i, |p i| ≤ 1/2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (ha : ∀ i, 0 ≤ dues i)
    (hM : M ≤ L) (hm : mesh I u ≤ α₀/(4*M^d₁)) (hd : ∀ i, 8*M*|p i| ≤ 1)
    (hs : 0 < σ) (hL : σ ≤ L) (hc : Ordered 𝒮)
    (ht : ∀ S ∈ 𝒮, 2*σ^2 ≤ Θ - elapsed u S)
    (h₁ : ∀ i, 0 < dues i → 4 ≤ elapsed u (window i)) (h₃ : ∀ i, 0 < dues i → elapsed u (window i) ≤ 4*(L:ℝ)^2)
    (hn : 0 < m) (h : ∀ S ∈ 𝒮, ∀ x, danger S x → hasRings g window site dues u S x K M m)
    (y : X) :
    restricted (drift p) u (fun w => hit 𝒮 (encounter danger δ) w ∧ dest δ w = y) ≤
      budget g window site dues p u / (m*a₀) * (8/σ)^d₁ := by
  have he : 0 < (m:ℝ)*a₀ := mul_pos (by positivity) (near_pos I _)
  have hr : ∀ a ∈ first none 𝒮 (encounter danger δ), (m:ℝ)*a₀ ≤ R₀ a := by
    intro a ha'
    have hh := (mem_filter.mp ha').2
    exact many_returns g window site dues h₂ hp hu hl ha hM hm hd (h _ hh.1 _ hh.2.1)
  exact (hit_cost_end g window site dues (drift_half hp) hu hl hs hL hc ht
    (encounter_local danger δ) ha he hr y).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (budget_le g window site dues hp hu hl ha h₁ h₃) he.le)
      (by positivity))

end AH.Census.Group.Heat.Motion
