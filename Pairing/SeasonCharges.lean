module

public import Pairing.SeasonDosing
public import Pairing.ListFixed
public import Pairing.HazePair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rates for both dimensions prior to choosing the density -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage Fibre Label Quotas Cubic Plate

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design
variable (P : Design I K)

theorem tune_one {z : ℝ} (hz : 0 < z) : tune z ≤ 1 :=
  pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (lt_min zero_lt_one hz).le (min_le_left ..))

theorem cubic_rates :
    ∃ (q : ℝ) (k : ℕ) (H B : ℝ),
      0 < tune (penny 1 q ^ 2) ∧ tune (penny 1 q ^ 2) ≤ 1 ∧
      P.admits H (tune (penny 1 q ^ 2)) ∧ Label.Prices P.fraction 1 H B q k := by
  obtain ⟨h,B,q,k,_,_,hp⟩ := Label.prices3 P.fraction_pos 1
  have hq : 0 < penny 1 q ^ 2 := pow_pos (toll_pos _ _ (pow_pos hp.scale.pos.1 _)) _
  obtain ⟨H,ha,hh⟩ := ((P.eventual_admits (tuned hq) (tune_one hq)).and
    (eventually_ge_atTop h)).exists
  have hm (z : ℝ) : Low.price P.fraction H z ≤ Low.price P.fraction h z := by
    rw [Low.price,Low.price,Real.exp_le_exp]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hh (half_pos P.fraction_pos).le) _
  exact ⟨q,k,H,B,tuned hq,tune_one hq,ha,hp.scale,
    (mul_le_mul_of_nonneg_left (hm _) zero_le_two).trans hp.pins,
    (hm B).trans hp.stock,hp.edge⟩

theorem sheet_rates (hx : 0 < ξ) (hy : ξ ≤ 1) :
    ∃ R : Plate.Rates P.fraction P.ratio, 1 ≤ R.H ∧ P.admits R.H ξ := by
  obtain ⟨B,hb⟩ := eventually_atTop.mp (P.eventual_admits hx hy)
  obtain ⟨R,hr⟩ := Thinning.larger_rates P.fraction_pos P.ratio (max 1 B)
    (zero_lt_one.trans_le (le_max_left ..))
  exact ⟨R,(le_max_left ..).trans hr,hb R.H ((le_max_right ..).trans hr)⟩

end Design

end AH.Mosaic.Atlas
