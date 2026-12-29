module

public import Pairing.MeshWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Uniformly small deterministic losses for short and cut intervals -/

@[expose] public section
noncomputable section
open Classical Filter Topology
namespace AH.Census.Group

variable {x y η D : ℝ} {L h m : ℕ}

structure Fine (D η y : ℝ) : Prop where
  short : 4 ≤ η*y
  long : 1152 ≤ η*D*y^198

theorem eventually_fine (hD : 0 < D) (hη : 0 < η) :
    ∀ᶠ y in atTop, Fine D η y := by
  have h₁ : Tendsto (fun y => η*y) atTop atTop := tendsto_id.const_mul_atTop hη
  have h₂ : Tendsto (fun y => η*D*y^198) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).const_mul_atTop (mul_pos hη hD)
  filter_upwards [h₁.eventually (eventually_ge_atTop 4),h₂.eventually (eventually_ge_atTop 1152)]
    with y hh hh'
  exact ⟨hh,hh'⟩

theorem Fine.loss (hf : Fine D η y) (hg : GapScales x y L h) (hη : 0 < η)
    (hm : lowerTime D y ≤ x*m) :
    x*(16*(L:ℝ)^2+h*m) ≤ η*m := by
  have hx := hg.pos
  have hy := zero_lt_one.trans_le hg.wide
  have hc : x*h ≤ η/2 := by
    have hh : 2/y ≤ η/2 := (div_le_iff₀ hy).mpr (by linarith only [hf.short])
    have he := hg.cap.trans hh
    push_cast at he
    linarith only [he,hx]
  have hd := mul_le_mul_of_nonneg_right hf.long (sq_nonneg y)
  have he : 144*y^2 ≤ η*(x*m)/2 := by
    unfold lowerTime at hm
    linarith only [hd,mul_le_mul_of_nonneg_left hm hη.le]
  have h₁ := pow_le_pow_left₀ (by positivity) hg.hi 2
  apply le_of_mul_le_mul_left _ hx
  linarith only [h₁,he,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ x*m)]

end AH.Census.Group
