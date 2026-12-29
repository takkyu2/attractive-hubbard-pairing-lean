module

public import Pairing.EditionLaw
public import Pairing.VeilProbe
import Mathlib.Tactic.Linarith

/-! # Keep at least half the partition function by testing two cells -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C J E Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ} {τ : Stamp (side n) (width X I)}
local notation "𝓜" => spacetime δ t U μ β i₀

variable [Fintype Ω]

namespace Edition

variable (D₀ : Edition C J Ω δ n t U μ β i₀) {j j' : J}
local notation "𝕎" => Edition.stencil D₀
local notation "𝕍" => Stencil.album 𝕎
local notation "𝕡" => Edition.prob D₀

variable {v₀ : Fin (side n)}
local notation "𝕫" => Sweep.partition δ t U μ β i₀ (side n)

open Veil QXY.Ray
variable {α : Mean Ω} {P₀ : Mean (Record X (side n))} {H p₀ : ℝ}
local notation "𝕏" => Beacon.samples δ t U μ β i₀ (side n)
local notation "𝕮" => 0 < Cubic.Mass.total 𝕏

variable [Fintype J] {Z₀ : Record X (side n) × Ω → Finset C}

local notation "𝕂" => (Edition.kept D₀)
local notation "𝕒" => (Edition.singleClosed D₀)

theorem half (hs : 𝕒) (hα : ∀ x, 𝕡 x = Quotas.prob α x) (hz : 𝕮)
    (hp : 0 ≤ p₀) (hq : p₀ ≤ 1/8) (hr : Rare (mixLaw α ((𝕏).law hz)) ρ Z₀ p₀)
    (hk : ∀ x T, (𝓜 T).det ≠ 0 → (∀ u, p₁ u ∉ Z₀ (T,x)) → 𝕂 x T) :
    𝕫 / 2 ≤ (𝕍).mass := by
  have hz' : 0 < 𝕫 := D₀.samples_eq ▸ hz
  have hl := mul_le_mul_of_nonneg_left (hr.two_probes hp hq p₁) hz'.le
  rw [← D₀.average hα hz] at hl
  rw [show 𝕫 / 2 = 𝕫 - 𝕫 * (1/2) by linarith]
  refine D₀.loss hs 𝕂 (fun _ _ h => h) (le_trans ?_ hl)
  refine sum_le_sum fun x _ => sum_le_sum fun T _ => ?_
  split
  · exact mul_nonneg (D₀.closed_nn _ _) (bit_nn _)
  next hn =>
    by_cases hd : (𝓜 T).det = 0
    · simp [closedWeight,hd]
    have he : ∃ u, p₁ u ∈ Z₀ (T,x) :=
      Classical.byContradiction fun h => hn (hk x T hd (fun u hu => h ⟨u,hu⟩))
    rw [bit_true he,mul_one]

end Edition

end AH.Fibre.Lane
