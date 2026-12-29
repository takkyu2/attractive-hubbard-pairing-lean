module

public import Pairing.EditionPin
public import Pairing.EditionThree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cubic transfer using the first row of the observation stage -/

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

variable (D₀ : Edition (Cell m) J Ω δ n t U μ β i₀) {j j' : J}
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

variable {x₁ x₂ : Cell m} {h : ℕ} {H A₀ : ℝ}

theorem three_pin (hs : 𝕓) (hc : D₀.central p 𝕋) (hg : ∀ z, firstSite δ ≠ p z)
    (hz : 0 < 𝕄) (hl : q₀ * 𝕫 ≤ 𝕄)
    (hp : Label.Prices (share c η D) 1 H A₀ q h)
    (T : (𝕌).Fits Link.src Link.dst (pins3 x₁ x₂) (route gap (pins3 x₁ x₂)) B k N D b η c
      (tune (penny 1 q ^ 2)))
    (ha : (𝕌).marks b c H (route gap (pins3 x₁ x₂)) (tighten (tighten (tune (penny 1 q ^ 2))))) :
    q₀/(2178*b*2) * 𝕫 ≤ 𝕉 := by
  have hb := T.pos
  have he := D₀.pin_transfer hs hc hg (b := 2178*b) (a₆ := 1) (by positivity)
    (by rw [one_mul]; exact (𝕌).pair_3 hz hp T ha) zero_le_one hl
  rwa [one_mul] at he

end Edition

end AH.Fibre.Lane
