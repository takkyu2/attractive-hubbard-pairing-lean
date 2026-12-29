module

public import Pairing.ExamPair
public import Pairing.DyadicLanePair
public import Pairing.DyadicAlbum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dyadic planar pair comparison for the album -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {C E J : Type} [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C}
    {ρ : C → C → ℕ} {B D k N : ℕ} {b a q c η ξ ε : ℝ}
open Veil Deck.Layout

namespace Album
variable [Fintype J] (A : Album C J)

open QXY QXY.Dipole Plate Cubic Quotas
variable {n h : ℕ} {x y : Cell n} {w₂ : Site n} {H A₀ D₀ : ℝ}
omit [Fintype C] [Fintype E]

theorem pair_dyadic (A : Album (Site n) J) (R : Rates (share c a D) D₀)
    (hz : 0 < A.mass) (hc : 2*(Deck.Layout.cap B k N:ℝ) ≤ D₀*R.H)
    (T : A.Fits Prod.fst tip (Park.pins w₂) (route dist (Park.pins w₂)) B k N D b a c
      (tune planar))
    (hs : A.marks b c R.H (route (Dyadic.metric dist) (Park.pins w₂)) (tighten (tighten (tune planar)))) :
    reward 192 * (1+(QXY.R w₂:ℝ)) ^ (-(384*softness) : ℝ) * (A.mass/4) ≤
      b * (A.opened true + A.opened false) := by
  have ht := T.sheet.pair_dyadic R (hz.trans_eq T.mass.symm) hc T.conditions (T.marksFor hs)
  rw [T.mass] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add (T.open_le _) (T.open_le _)) T.pos.le)

end Album
end AH.Fibre.Lane
