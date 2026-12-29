module

public import Pairing.SeasonDesign
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Verify the inner, residual and outer reaches with one density-independent design -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design
variable (P : Design I K)
local notation "𝓪" => (reachSize σ P.D P.R)
local notation "𝓫" => (((P.s*(4*w):ℕ):ℝ))
local notation "𝓬" => (((P.belt*(4*w):ℕ):ℝ))
local notation "𝓭" => (((P.outer*(4*w):ℕ):ℝ))
local notation "𝓮" => (((2*(P.belt+1)+4)*(4*w):ℕ):ℝ)

theorem residual (hs : 1 ≤ σ) (hw : σ ≤ w) : 𝓪+𝓪+(𝓪+1+1) ≤ 𝓫 := by
  have hD := P.positive_D
  have hR := P.positive_R
  have hu := mul_le_mul_of_nonneg_right P.rooms (Nat.cast_nonneg (α := ℝ) w)
  have hl := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*P.D+P.R by linarith)
  unfold reachSize
  push_cast
  linarith only [hu,hl,hs,hw]

theorem reach (hs : 1 ≤ σ) (hw : σ ≤ w) : 𝓪 ≤ 𝓫 := by
  have ha : 0 ≤ 𝓪 := by
    have := P.positive_R
    have := zero_lt_one.trans_le P.positive_D
    have := zero_lt_one.trans_le hs
    unfold reachSize
    positivity
  linarith only [P.residual hs hw,ha]

theorem covered (hs : 1 ≤ σ) (hw : σ ≤ w) : 𝓪 ≤ 𝓬 :=
  (P.reach hs hw).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ P.below))

theorem scanning (hs : 1 ≤ σ) (hw : σ ≤ w) : 𝓪+𝓪+(𝓮+1+1) ≤ 𝓭 := by
  have h := P.reach hs hw
  unfold outer
  push_cast at h ⊢
  linarith only [h,hs,hw]

theorem wide (he : σ = P.v*w) :
    ((((2*4+4)*(4*w):ℕ):ℝ)+σ ≤ P.D*σ) := by
  rw [he]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right P.corridor (Nat.cast_nonneg (α := ℝ) w)]

theorem extend_box (hs : 1 ≤ σ) (he : σ = P.v*w) : P.envelope w σ + 1 ≤ P.C*σ := by
  unfold envelope
  rw [he] at hs ⊢
  push_cast
  linarith only [mul_le_mul_of_nonneg_right P.extend (Nat.cast_nonneg (α := ℝ) w),hs]

end Design

end AH.Mosaic.Atlas
