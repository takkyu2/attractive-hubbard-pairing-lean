module

public import Pairing.EditionPin
public import Pairing.DyadicEditionTwo
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Planar transfer using the first row of the observation stage -/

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

open QXY QXY.Dipole QXY.Ray Plate Cubic Quotas

namespace Edition

variable (D₀ : Edition (Site m) J Ω δ n t U μ β i₀) {j j' : J}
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
local notation "𝕄" => Album.mass 𝕌

variable {w₂ : Site m}

theorem two_pin (hs : 𝕓) (hc : D₀.central p 𝕋) (hg : ∀ z, firstSite δ ≠ p z)
    (hz : 0 < 𝕄) (hl : q₀ * 𝕫 ≤ 𝕄)
    (R : Rates (share c η D) c₀) (he : 2*(Deck.Layout.cap B k N:ℝ) ≤ c₀*R.H)
    (T : (𝕌).Fits Prod.fst tip (Park.pins w₂) (route dist (Park.pins w₂)) B k N D b η c
      (tune planar))
    (ha : (𝕌).marks b c R.H (route (Dyadic.metric dist) (Park.pins w₂)) (tighten (tighten (tune planar)))) :
    reward 192 * (1+(QXY.R w₂:ℝ)) ^ (-(384*softness) : ℝ)/4*q₀/(b*2) * 𝕫 ≤ 𝕉 := by
  refine D₀.pin_transfer hs hc hg T.pos ?_ ?_ hl
  · refine le_trans (le_of_eq ?_) ((𝕌).pair_dyadic R hz he T ha)
    ring
  have hr := reward_pos 192
  positivity

end Edition

end AH.Fibre.Lane
