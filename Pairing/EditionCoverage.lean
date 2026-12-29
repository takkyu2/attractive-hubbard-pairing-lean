module

public import Pairing.EditionBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coverage by accepted recordings averaged over auxiliary random choices -/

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

variable [Fintype Ω]

namespace Edition

variable (D₀ : Edition C J Ω δ n t U μ β i₀) {j j' : J}
local notation "𝕎" => Edition.stencil D₀
local notation "𝕍" => Stencil.album 𝕎

local notation "𝕔" => Edition.closedWeight D₀

local notation "𝔻" => Edition.kept D₀
local notation "𝕒" => Edition.singleClosed D₀

variable {v₀ : Fin (side n)}
local notation "𝕫" => Sweep.partition δ t U μ β i₀ (side n)

variable [Fintype J]

theorem lower (hs : 𝕒) (g : Ω → 𝒯 → Prop) (h : ∀ x T, g x T → 𝔻 x T) :
    (∑ x, ∑ T, if g x T then 𝕔 x T else 0) ≤ (𝕍).mass := by
  rw [D₀.retained hs]
  refine sum_le_sum fun x _ => sum_le_sum fun T _ => ?_
  split
  next ha => rw [ite_eq_left (h _ _ ha)]
  split
  · exact D₀.closed_nn _ _
  exact le_rfl

theorem full (hs : 𝕒) (h : ∀ x T, 𝕔 x T ≠ 0 → 𝔻 x T) :
    (𝕍).mass = 𝕫 := by
  rw [D₀.retained hs,← D₀.total]
  refine sum_congr rfl fun x _ => sum_congr rfl fun T _ => ?_
  split
  · rfl
  next he => exact (not_ne_iff.mp (mt (h _ _) he)).symm

theorem loss (hs : 𝕒) (g : Ω → 𝒯 → Prop) (h : ∀ x T, g x T → 𝔻 x T)
    (hl : (∑ x, ∑ T, if g x T then 0 else 𝕔 x T) ≤ ε) :
    𝕫 - ε ≤ (𝕍).mass := by
  refine le_trans ?_ (D₀.lower hs g h)
  rw [← D₀.total,sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl hl)
  simp only [← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun T _ => ?_
  split <;> simp

end Edition

end AH.Fibre.Lane
