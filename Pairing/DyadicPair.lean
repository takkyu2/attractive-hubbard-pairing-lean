module

public import Pairing.HazePair
public import Pairing.DyadicQuota
public import Pairing.DyadicPlane
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Planar pair comparison with logarithmic tests on the original records -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

open Cubic QXY QXY.Dipole Quotas Plate Deck.Layout
variable {n N b i : ℕ} {x y : Cell n} {w : Site n} {B D : ℝ}

theorem pairDyadic (M : Mix Prod.fst tip (Park.pins w) η J) (R : Rates η D)
    (hz : 0 < M.mass) (hc : 2*(cap b k N:ℝ) ≤ D*R.H)
    (T : M.Criteria (route dist (Park.pins w)) b k N (tune planar))
    (hs : M.before R.H (route (Dyadic.metric dist) (Park.pins w)) (tighten (tighten (tune planar)))) :
    reward 192 * (1+(QXY.R w:ℝ)) ^ (-(384*softness) : ℝ) * (M.mass/4) ≤
      M.cutSum true + M.cutSum false := by
  obtain ⟨μ,hm⟩ := M.choose hz
  rw [← M.opened,← M.opened]
  have hh := T.reduced (Dyadic.shortcut dist (Park.pins w)) (tuned planar_pos) hm hz hs
  have ht : 0 ≤ min 1 planar := le_min zero_le_one planar_pos.le
  have hq := (hh.release (Dyadic.measure plane) ht (min_le_left ..)).weaken ht (min_le_right ..)
  exact hm.two hz (M.capacity (T.cap_edges hc)) (Dyadic.planar hq)

end AH.Fibre
