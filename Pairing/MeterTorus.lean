module

public import Pairing.SightRoute
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mass of the exponential envelope in the presence of a short circuit -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

theorem envelope_sum (p : Bool → Label m X) (hd : Fintype.card I ≤ 3)
    (hb : 1 ≤ b) (y : Label m X) :
    ∑ z, envelope (Veil.route (length g) p) b z y ≤ 768 := by
  apply le_trans _ (port_sum g p hd y)
  refine sum_le_sum fun z _ => ?_
  have hh := (port_geometry p (geometry g)).swap z y
  rw [envelope,Matrix.of_apply,hh]
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb)

end AH.Sweep.Beacon
