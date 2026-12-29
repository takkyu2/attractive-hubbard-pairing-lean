module

public import Pairing.HazeQuota
public import Pairing.VeilThree
public import Pairing.VeilTwo
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-point lower bounds without table or label hypotheses -/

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

def tune (a : ℝ) := ((min 1 a)^2)^2

theorem tuned (ha : 0 < a) : 0 < tune a :=
  pow_pos (pow_pos (lt_min zero_lt_one ha) _) _

theorem quality {M : Mix u v p η J} {x : Ω → M.plan.Out} (hz : 0 < M.mass)
    (hm : M.plan.Samples μ x M.mass) (ha : 0 < a) (hd : Veil.Measure d)
    (T : M.Criteria (route d p) b k N (tune a))
    (hs : M.before H (route d p) (tighten (tighten (tune a)))) :
    Rare μ d (fun o => M.plan.need H (M.view x o)) a := by
  have hh := T.applied (tuned ha) hm hz hs
  have ht : 0 ≤ min 1 a := le_min zero_le_one ha.le
  exact (hh.release hd ht (min_le_left ..)).weaken ht (min_le_right ..)

theorem pair3 (M : Mix Link.src Link.dst (pins3 x y) η J) (hz : 0 < M.mass)
    (hp : Prices η 1 H B q i)
    (T : M.Criteria (route gap (pins3 x y)) b k N (tune (penny 1 q ^ 2)))
    (hs : M.before H (route gap (pins3 x y)) (tighten (tighten (tune (penny 1 q ^ 2))))) :
    M.mass ≤ 2178 * (M.cutSum true + M.cutSum false) := by
  have ht : 0 < penny 1 q := toll_pos _ _ (pow_pos hp.scale.pos.1 _)
  exact Veil.three M hz hp fun _ hm => quality hz hm (pow_pos ht _) cube T hs

theorem pair2 (M : Mix Prod.fst tip (Park.pins w) η J) (R : Rates η D)
    (hz : 0 < M.mass) (hc : 2*(cap b k N:ℝ) ≤ D*R.H)
    (T : M.Criteria (route dist (Park.pins w)) b k N (tune planar))
    (hs : M.before R.H (route dist (Park.pins w)) (tighten (tighten (tune planar)))) :
    reward 192 * (1+(QXY.R w:ℝ)) ^ (-(384*softness) : ℝ) * (M.mass/4) ≤
      M.cutSum true + M.cutSum false :=
  Veil.two M R hz (T.cap_edges hc) fun _ hm => quality hz hm planar_pos plane T hs

end AH.Fibre
