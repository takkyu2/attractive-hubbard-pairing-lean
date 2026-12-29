module

public import Pairing.LanePair
public import Pairing.DyadicPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dyadic planar pair comparison for the sheet -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {I Y X R C E J : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype R]
    [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C} {d : Y → C}
    {W : I → Pick Y → X → ℝ} {G : I → C → Prop} {g : Graph I (Pick Y) X R}
    {V : (I → Pick Y) → (I → X) → Finset I → ℝ}
    {B D k N : ℕ} {b a q c η ξ ε : ℝ} {r : I ≃ Y} {w : I → Option Bool}

open Veil QXY QXY.Dipole Plate Cubic Quotas
namespace Sheet
variable [Fintype J] {n h : ℕ} {x y : Cell n} {w₂ : Site n} {H A D₀ : ℝ}

theorem pair_dyadic (S : Sheet Prod.fst tip (Park.pins w₂) b η J) (R : Rates η D₀)
    (hz : 0 < S.closedMass) (hc : 2*(Deck.Layout.cap B k N:ℝ) ≤ D₀*R.H)
    (T : S.Conditions (route dist (Park.pins w₂)) B k N (tune planar))
    (hs : S.marks R.H (route (Dyadic.metric dist) (Park.pins w₂)) (tighten (tighten (tune planar)))) :
    reward 192 * (1+(QXY.R w₂:ℝ)) ^ (-(384*softness) : ℝ) * (S.closedMass/4) ≤
      b * (S.openMass true + S.openMass false) := by
  have hm := pairDyadic S.mix R (hz.trans_eq S.mass.symm) hc T.prove (S.initial hs)
  rwa [S.mass,S.opening,S.opening,← mul_add] at hm

end Sheet
end AH.Fibre.Lane
