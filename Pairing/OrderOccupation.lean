module

public import Pairing.OrderJoint
public import Pairing.Planar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Divergence of planar uniform-mode occupation with vanishing condensate fraction -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Ordered
open Filter Topology Mosaic.Atlas Mosaic.Atlas.Design Mosaic.Atlas.Design.Dilute Mosaic.Atlas.Design.Dilute.Schedule Census.Group

variable {t U ν β μ K ε c : ℝ} {l : ℕ}

theorem linear (h : Small K ν) (f : SquarePairs K ν t U β l) :
    coefficient2 K * ν * side l ≤
    (Fintype.card (Plane l):ℝ)*uniform (square l) t U (chem 2 t U ν) β := by
  have hs : 0 < (side l:ℝ) := by unfold side; positivity
  have hc := mul_pos (coefficient2_pos h.scale) h.pos
  have he : coefficient2 K * ν * (side l:ℝ)⁻¹ ≤ uniform (square l) t U (chem 2 t U ν) β := by
    apply macroscopic
    intro x y
    refine le_trans ?_ (f.below x y)
    apply mul_le_mul_of_nonneg_left _ hc.le
    have hr : R (y-x) < side l := by
      rw [← width_plane]
      exact Spectral.width_lt _
    have hd : 1 + (R (y-x):ℝ) ≤ side l := by exact_mod_cast (by omega : 1+R (y-x) ≤ side l)
    rw [← Real.rpow_neg_one]
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) hd (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le (by simp) (neg_le_neg exponent_small.le))
  rw [Planar.card_site,Nat.cast_pow]
  exact le_trans (le_of_eq (by field_simp))
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))

theorem occupation (h : Small K ν) (ht : 0 < t) (hu : 0 < U) (hb : 0 < β)
    (hf : ∀ᶠ l in atTop, SquarePairs K ν t U β l) :
    Tendsto (fun l => (Fintype.card (Plane l):ℝ) *
      uniform (square l) t U (chem 2 t U ν) β) atTop atTop ∧
    Tendsto (fun l => uniform (square l) t U (chem 2 t U ν) β) atTop (𝓝 0) := by
  refine ⟨?_,Planar.no_order ht.le hu.le hb.le⟩
  have hs : Tendsto (fun l => (side l:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  refine tendsto_atTop_mono' atTop (hf.mono fun _ f => linear h f) ?_
  exact hs.const_mul_atTop (mul_pos (coefficient2_pos h.scale) h.pos)

end AH.Ordered
