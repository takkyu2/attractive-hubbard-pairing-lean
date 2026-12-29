module

public import Pairing.TrioAngle
public import Pairing.TrioGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The angle for the endpoint law does not change with the refinement -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "N₇" => side n

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "𝒱₀" => (denom q W)

local notation "𝓛₁" => (F.cut i false)
local notation "𝓡₁" => (F.cut j true)
local notation "𝓐₁" => (Focus i j q)

variable {c d r s : ℕ}

variable {w : ℕ}

variable {F} (z : F.Aligned A K q W m k)
include z

theorem Aligned.same_angle (hf : 𝓐₁) : F.ratio i j = angle A q W m := by
  have hd : ((𝓡₁).val-(𝓛₁).val)/2 = (2*A*𝒱₀-1)*F.edge := by
    have he := z.angle_gap hf
    rw [z.angle_ticks] at he
    omega
  have hn : N₇ = (side m*𝒱₀)*F.edge := by rw [z.mesh,z.divide,Nat.mul_assoc]
  have := F.pos
  rw [ratio,hd,hn,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ (by positivity : (F.edge:ℝ) ≠ 0)]
  rfl

end AH.Census.Group.Trio
