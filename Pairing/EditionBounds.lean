module

public import Pairing.EditionOpen
public import Pairing.GridSlope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Open sums and closed second moments are dominated by the physical sweep -/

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
local notation "𝕍" => Stencil.album 𝕎
local notation "𝕡" => Edition.prob D₀
local notation "𝔽" => Edition.closed D₀

local notation "𝕔" => Edition.closedWeight D₀
local notation "𝕠" => Edition.openWeight D₀

local notation "𝕒" => Edition.singleClosed D₀
local notation "𝕓" => Edition.singleOpen D₀

variable {v₀ : Fin (side n)}
local notation "𝕋" => tick (width X I) v₀
local notation "𝕫" => Sweep.partition δ t U μ β i₀ (side n)
local notation "𝕞" => Sweep.marked δ t U μ β i₀
local notation "𝕘" => Sweep.score δ t U μ β i₀
local notation "𝕟" => (∑ T : 𝒯, Records.mass U β T * (Matrix.det (𝓜 T)^2 * 𝕘 T ^ 2))

theorem integrate (F : 𝒯 → ℝ) :
    (∑ x, ∑ T, 𝕡 x * F T) = ∑ T, F T := by
  simp_rw [← mul_sum,← sum_mul,D₀.norm,one_mul]

theorem total : (∑ x, ∑ T, 𝕔 x T) = 𝕫 := by
  unfold closedWeight
  rw [D₀.integrate]
  simp only [Sweep.grid_value]
  rfl

theorem cofactor (z : Bool) :
    (∑ x, ∑ T, 𝕠 p 𝕋 z x T) = 𝕞 (p z) (p (!z)) (side n) := by
  unfold openWeight
  rw [D₀.integrate]
  exact Sweep.at_interior_total _ _ _ _ _ _ _ _ _

variable [Fintype J]

theorem open_bound (hs : 𝕓) (hc : D₀.central p 𝕋) (z : Bool) :
    (𝕍).opened z ≤ 𝕞 (p z) (p (!z)) (side n) := by
  rw [D₀.open_sum hs hc,← D₀.cofactor (v₀ := v₀)]
  refine sum_le_sum fun x _ => sum_le_sum fun T _ => ?_
  split
  · exact le_rfl
  exact D₀.open_nn z x T

theorem upper (hs : 𝕒) (F : 𝒯 → ℝ) (hn : ∀ T, 0 ≤ F T) :
    (𝕍).sum (fun j r f => F (𝔽 j r f)) ≤ ∑ T, Records.mass U β T * (Matrix.det (𝓜 T)^2 * F T) := by
  rw [D₀.closed_sum hs (fun _ => F),← D₀.integrate]
  refine sum_le_sum fun x _ => sum_le_sum fun T _ => ?_
  split
  · exact le_of_eq (by simp only [closedWeight,mul_assoc])
  exact mul_nonneg (D₀.nn x) (mul_nonneg (D₀.pos T) (mul_nonneg (sq_nonneg _) (hn T)))

def field : (𝕍).Field := fun j r f => 𝕘 (𝔽 j r f)

local notation "𝕗" => Edition.field D₀

theorem second (hs : 𝕒) :
    (𝕍).sum (fun j r f => (𝕗 j r f)^2) ≤ 𝕟 :=
  D₀.upper hs (fun T => 𝕘 T ^ 2) fun _ => sq_nonneg _

end Edition

end AH.Fibre.Lane
