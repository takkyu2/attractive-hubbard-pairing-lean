module

public import Pairing.Elevated
public import Pairing.Reindexed
import Mathlib.Tactic.Positivity

/-! # A uniform inverse estimate and a separate estimate for escaping the mask -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
open Wick.Patch GibbsTrace Census.Group

variable {L k : ℕ} {χ : Node X I N → ℝ}
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "Y" => dilate t U


variable {H : SqR (Node X I N)} {m : Node X I N → ℕ}
  [LinearOrder σ] [Fintype σ] {h : ℕ} {ν : ℝ}

open Census
local notation "d₀" => Fintype.card I
local notation "Z₁" => (backbone ℛ + H)


def Damped (δ : I → X) (t U μ β : ℝ) (T : Record X N)
    (A : σ → Placed (Depth N (width X I)) X) (M : SqR (Node X I N))
    (L k : ℕ) (χ : Node X I N → ℝ) :=
  let W := lines δ t U μ β T
  let G := (pulled W A M)⁻¹
  let d := dilate t U
  (∀ i j, |G i j| ≤ 2*d^163) ∧
    ∀ i j, χ (position W A i) = 0 → ∀ z, z ∉ Set.range (position W A) →
      close δ T L z (origin W A j) → |G i j| * (d^10)^(k+1) ≤ 2*d^163

theorem damped (hc : PrimaryChange A Λ H) (he : masked χ Λ H)
    (hp : deep δ T r₁ c₁ L k χ) (hh : Tiled ℛ Λ A)
    (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt N*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hq : ∀ z, Piece.regular (Y^51) (pieces H A z)) :
    Damped δ t U μ β T A Z₁ L k χ := by
  have hb := one_le_pow₀ (n := 10) hg.wide
  have hw {f : Node X I N → ℝ} (hf : Moderate δ T t U μ β A f (Y^10))
      (i j : Labels Λ A) :
      |(pulled Λ A Z₁)⁻¹ i j| * f (c₁ i) ≤ 2*Y^163 * f (r₁ j) := by
    have hi' := linked_inverse hc hh hd' hi ht hU hβ hn hv hμ hd hg hl (fun _ => hq) hf
      (recode Λ H A i) (recode Λ H A j)
    rw [recode_position,recode_origin,← recode_inv] at hi'
    exact hi'
  have hw' : Moderate δ T t U μ β A (fun _ => 1) (Y^10) :=
    ⟨fun _ => zero_le_one,fun _ _ _ => by simpa using hb,fun _ _ _ => by simpa using hb⟩
  refine ⟨fun i j => by simpa only [mul_one] using hw hw' i j,?_⟩
  intro i j h₁ z h₂ h₃
  obtain ⟨b,hb'⟩ := hp.cushion
  have hx := hw (hb'.weight he hh hl hq hb) i j
  rw [hb'.top _ h₁,hb'.base z _ (.inr h₂) h₃,pow_zero,mul_one] at hx
  exact hx

end AH.Sweep.Panel
