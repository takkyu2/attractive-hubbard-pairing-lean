module

public import Pairing.SliceEdition
public import Pairing.DyadicVariance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Layerwise winding from logarithmic spatial tests on electronic records -/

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

open QXY QXY.Dipole QXY.Ray Plate Cubic Quotas

namespace Edition

variable {K : Type} [Fintype K]
variable (D₀ : Edition (K × Site m) J Ω δ n t U μ β i₀) {j j' : J}
local notation "𝕎" => Edition.stencil D₀

local notation "𝕒" => Edition.singleClosed D₀

variable {v₀ : Fin (side n)}
local notation "𝕫" => Sweep.partition δ t U μ β i₀ (side n)
local notation "𝕘" => Sweep.score δ t U μ β i₀
local notation "𝕟" => (∑ T : 𝒯, Records.mass U β T * (Matrix.det (𝓜 T)^2 * 𝕘 T ^ 2))

open Veil Deck.Layout
variable [Fintype J] {q₀ c₀ a₆ h₉ : ℝ}
local notation "𝕌" => (Stencil.album 𝕎)
local notation "𝕄" => Album.mass 𝕌

variable {L : ℕ}
local notation "𝕜" => Fintype.card X
local notation "𝕽" => Edition.turns D₀ L

open Stack
variable {p₀ : Bool → K × Site m} {d₀ : K × Site m → K × Site m → ℕ} {B₀ : ℝ}

theorem dyadicStiffness (hs : 𝕒) (hL : 0 < L) (hβ : 0 < β)
    (hz : 0 < 𝕄) (hl : q₀ * 𝕫 ≤ 𝕄)
    (R : Rates (share c η D) h₉) (he : 2*(Deck.Layout.cap B k N:ℝ) ≤ h₉*R.H)
    (T : (𝕌).Fits (Stack.lift K (@Prod.fst (Site m) Bool)) (Stack.lift K tip) p₀
      d₀ B k N D b η c planar)
    (hd : ∀ j x y, dist x y ≤ d₀ (j,x) (j,y))
    (ha : (𝕌).marks b c R.H (Dyadic.metric d₀) (tighten (tighten planar)))
    (v : Bool) (S : (𝕌).Lifts (Stack.lift K (@Prod.fst (Site m) Bool))
      (Stack.lift K tip) L (fun e => Assigned.seam v e.2))
    (hh : S.localError 𝕽 B₀)
    (hn : 2*B₀^2 ≤ reward 8 / 64)
    (hp : c₀ * 𝕜 * β ≤ q₀ * ((Fintype.card K:ℝ) * (reward 8 / 64 - 2*B₀^2)) * (L:ℝ)^2) :
    c₀ * (𝕫 * 𝕜) ≤ β * 𝕟 := by
  have h₁ := (𝕌).dyadic_variance R hz he T hd ha v S hL (𝕽) hh
  apply D₀.transfer hs hL hβ (mul_nonneg (by positivity) (sub_nonneg.mpr hn)) hl _ h₁ hp
  rw [← D₀.total]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => D₀.closed_nn _ _

end Edition

end AH.Fibre.Lane
