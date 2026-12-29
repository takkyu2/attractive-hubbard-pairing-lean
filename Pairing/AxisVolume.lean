module

public import Pairing.AxisPrice
public import Pairing.DyadicEdition
public import Pairing.EditionSecured

/-! # A lower bound for the electronic current from the same recorded class -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock QXY.Ray

variable {X I C J E Ω Λ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {s : Scene C X I n} {z : Bool} {x : Ω} {k : Λ}
variable {key : Ω → Option Bool → Record X (side n) → Λ}
    {P : Ω → Record X (side n) → Prop} {T : Record X (side n)}
    {α : Mean Ω}

open Veil Deck.Layout Plate Mosaic.Atlas
variable {K : Type} [Fintype K] [Fintype Ω] [Fintype J]
    {u₀ : Bool → K × QXY.Site m} {p : Bool → X}
    {d d' : K × QXY.Site m → K × QXY.Site m → ℕ}
    {a b c η H B : ℝ} {k N D l : ℕ}
    {τ : Stamp (side n) (width X I)}
    {D₀ : Edition (K × QXY.Site m) J Ω δ n t U μ β i₀}
local notation "𝒰" => (Stack.lift K (@Prod.fst (QXY.Site m) Bool))
local notation "𝒱" => (Stack.lift K (@QXY.tip m))
local notation "𝒲" => (D₀.stencil.album)
local notation "𝒳" => (AH.side l)

namespace Edition

theorem Secured.current (h : D₀.Secured 𝒰 𝒱 p τ u₀ d d' k N D b a c H Veil.planar)
    (hβ : 0 < β) (hB : 0 < B)
    (hv : (Fintype.card X:ℝ) ≤ (Fintype.card K:ℝ)*B*(𝒳:ℝ)^2)
    (R : Rates (share c a D) η) (hR : R.H = H)
    (he : 2*(Deck.Layout.cap 3 k N:ℝ) ≤ η*H)
    (hd : ∀ j x y, dist x y ≤ d (j,x) (j,y))
    (hd' : d' = d ∨ d' = Dyadic.metric d)
    (S : Album.Lifts 𝒲 𝒰 𝒱 𝒳 (fun e => Assigned.seam false e.2))
    (hS : S.error (D₀.turns 𝒳) (Torque.error l)) :
    current_bound δ t U μ β i₀ n (Torque.gain B β) := by
  have hl := h.half
  rw [div_eq_inv_mul,← one_div] at hl
  have hi : S.localError (D₀.turns 𝒳) (Torque.error l) :=
    fun _ _ _ _ _ _ h₁ h₂ _ => hS _ _ _ _ _ h₁ h₂
  have ha := h.marks
  rw [← hR] at ha he
  rcases hd' with rfl|rfl
  · exact D₀.localized h.closed (NeZero.pos _) hβ h.positive hl R he h.ready.some hd ha false S hi
      (Torque.fits l) (Torque.cost hB hβ hv)
  exact D₀.dyadicStiffness h.closed (NeZero.pos _) hβ h.positive hl R he h.ready.some hd ha false S hi
    (Torque.fits l) (Torque.cost hB hβ hv)

end Edition

end AH.Fibre.Lane
