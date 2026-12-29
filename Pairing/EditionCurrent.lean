module

public import Pairing.EditionLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalization of the winding observable in the microscopic response -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C J E Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ} {τ : Stamp (side n) (width X I)}
local notation "𝒯" => Record X (side n)
local notation "𝓜" => spacetime δ t U μ β i₀

variable [Fintype Ω]

namespace Edition

variable (D₀ : Edition C J Ω δ n t U μ β i₀) {j j' : J}
local notation "𝕎" => Edition.stencil D₀

local notation "𝕒" => Edition.singleClosed D₀

variable {v₀ : Fin (side n)}
local notation "𝕫" => Sweep.partition δ t U μ β i₀ (side n)
local notation "𝕘" => Sweep.score δ t U μ β i₀
local notation "𝕗" => Edition.field D₀
local notation "𝕟" => (∑ T : 𝒯, Records.mass U β T * (Matrix.det (𝓜 T)^2 * 𝕘 T ^ 2))

open Veil Deck.Layout
variable [Fintype J] {q₀ c₀ a₆ h₉ : ℝ}
local notation "𝕌" => (Stencil.album 𝕎)
local notation "𝕄" => Album.mass 𝕌

variable {L : ℕ}
local notation "𝕜" => Fintype.card X
local notation "𝕣" => (∑ T : 𝒯, Records.mass U β T * (Matrix.det (𝓜 T)^2 * (β * 𝕘 T / L)^2))

def turns (L : ℕ) : (𝕌).Field := fun j r f => β * 𝕗 j r f / L

local notation "𝕽" => Edition.turns D₀ L

theorem turns_le (hs : 𝕒) :
    (𝕌).sum (fun j r f => (𝕽 j r f)^2) ≤ 𝕣 :=
  D₀.upper hs (fun T => (β * 𝕘 T / L)^2) fun _ => sq_nonneg _

omit [Fintype Ω] [Fintype J] in
theorem normalize (hL : 0 < L) :
    𝕣 * (L:ℝ)^2 = β * (β * 𝕟) := by
  have hp : (L:ℝ) ≠ 0 := by positivity
  simp only [sum_mul,mul_sum]
  refine sum_congr rfl fun T _ => ?_
  field_simp

theorem transfer (hs : 𝕒) (hL : 0 < L) (hβ : 0 < β) (hn : 0 ≤ a₆)
    (hl : q₀ * 𝕫 ≤ 𝕄) (hz : 0 ≤ 𝕫)
    (hm : 𝕄 * a₆ ≤ (𝕌).sum (fun j r f => (𝕽 j r f)^2))
    (hp : c₀ * 𝕜 * β ≤ q₀ * a₆ * (L:ℝ)^2) :
    c₀ * (𝕫 * 𝕜) ≤ β * 𝕟 := by
  apply le_of_mul_le_mul_left _ hβ
  rw [← normalize hL]
  calc
    _ = 𝕫 * (c₀ * 𝕜 * β) := by ring
    _ ≤ 𝕫 * (q₀ * a₆ * (L:ℝ)^2) := mul_le_mul_of_nonneg_left hp hz
    _ = (q₀ * 𝕫) * a₆ * (L:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (((mul_le_mul_of_nonneg_right hl hn).trans hm).trans (D₀.turns_le hs)) (sq_nonneg _)

end Edition

end AH.Fibre.Lane
