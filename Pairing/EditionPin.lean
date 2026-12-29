module

public import Pairing.PinBound
public import Pairing.EditionFits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Use both directions of a first-row opening in the physical sweep -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C J E Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ} {τ : Stamp (side n) (width X I)}

variable [Fintype Ω]

namespace Edition

variable (D₀ : Edition C J Ω δ n t U μ β i₀) {j j' : J}
local notation "𝕊" => Edition.scene D₀ j
local notation "𝕎" => Edition.stencil D₀

local notation "𝕓" => Edition.singleOpen D₀

variable {v₀ : Fin (side n)}
local notation "𝕋" => pinSlot X I v₀
local notation "𝕫" => Sweep.partition δ t U μ β i₀ (side n)
local notation "𝕞" => Sweep.marked δ t U μ β i₀

open Veil Deck.Layout
variable [Fintype J] {q₀ c₀ a₆ h₉ : ℝ}
local notation "𝕉" => (𝕞 (p true) (p false) (side n) + 𝕞 (p false) (p true) (side n))
local notation "𝕌" => (Stencil.album 𝕎)
local notation "𝕊₀" => (Album.opened 𝕌 true + Album.opened 𝕌 false)
local notation "𝕄" => Album.mass 𝕌

theorem pin_open_bound (hs : 𝕓) (hc : D₀.central p 𝕋)
    (hp : ∀ z, firstSite δ ≠ p z) (z : Bool) :
    Album.opened 𝕌 z ≤ 2*𝕞 (p z) (p (!z)) (side n) := by
  rw [D₀.open_sum hs hc]
  refine le_trans (b := ∑ x, ∑ T, D₀.openWeight p 𝕋 z x T) ?_ ?_
  · refine sum_le_sum fun x _ => sum_le_sum fun T _ => ?_
    split
    · exact le_rfl
    exact D₀.open_nn z x T
  unfold openWeight
  rw [D₀.integrate]
  exact pin_total_bound _ _ _ _ _ _ _ _ (hp _) D₀.pos

theorem pin_transfer (hs : 𝕓) (hc : D₀.central p 𝕋)
    (hp : ∀ z, firstSite δ ≠ p z) (hb : 0 < b) (h : a₆ * 𝕄 ≤ b * 𝕊₀)
    (hn : 0 ≤ a₆) (hz : q₀ * 𝕫 ≤ 𝕄) :
    a₆*q₀/(b*2) * 𝕫 ≤ 𝕉 := by
  have h₂ : 𝕊₀ ≤ 2*𝕉 := by
    rw [mul_add]
    exact add_le_add (D₀.pin_open_bound hs hc hp true) (D₀.pin_open_bound hs hc hp false)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < b*2),mul_assoc,
    mul_comm _ (b*2),mul_assoc b]
  exact ((mul_le_mul_of_nonneg_left hz hn).trans h).trans
    (mul_le_mul_of_nonneg_left h₂ hb.le)

end Edition

end AH.Fibre.Lane
