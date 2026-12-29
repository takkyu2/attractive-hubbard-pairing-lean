module

public import Pairing.TrioClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A fixed cut ratio throughout the cofinal family of fine grids -/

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
local notation "𝒜₀" => (Sizes A K q W)

local notation "𝓛₁" => (F.cut i false)
local notation "𝓡₁" => (F.cut j true)
local notation "𝓐₁" => (Focus i j q)

def angle (A q W m : ℕ) : ℝ :=
  ((2*A*denom q W-1:ℕ):ℝ) / ((side m:ℝ)*denom q W)

theorem Sizes.angle_mem (s : 𝒜₀) (hm : 8*A ≤ side m) :
    angle A q W m ∈ Set.Icc (0:ℝ) (1/4) := by
  have hp := s.denom_pos
  unfold angle
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have hh := Nat.mul_le_mul_right 𝒱₀ hm
  have hb : (2*A*𝒱₀-1)*4 ≤ side m*𝒱₀ := by
    apply le_trans _ hh
    rw [Nat.mul_assoc 2 A,Nat.mul_assoc 8 A]; omega
  exact_mod_cast hb

variable {F} (z : F.Aligned A K q W m k)
include z

theorem Aligned.angle_ticks :
    short (angle A q W m) N₇ = (2*A*𝒱₀-1)*F.edge := by
  have hn : N₇ = (side m*𝒱₀)*F.edge := by
    rw [z.mesh,z.divide,Nat.mul_assoc]
  have hp := z.counts.denom_pos
  rw [short,angle,hn,Nat.cast_mul,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity),
    ← Nat.cast_mul,Nat.floor_natCast]

theorem Aligned.angle_gap (h : 𝓐₁) :
    (𝓡₁).val = (𝓛₁).val+2*short (angle A q W m) N₇ := by
  have he := z.residual h
  have hl : 1 ≤ 2*A*𝒱₀ := Nat.mul_pos (Nat.mul_pos (by decide) z.counts.live) z.counts.denom_pos
  have hf : (2*A*𝒱₀-1)*F.edge + F.edge = 2*A*k := by
    rw [z.divide,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hl,Nat.mul_assoc (2*A)]
  rw [z.width,runLength,Nat.add_mul,Nat.mul_assoc 4 A] at he
  simp only [Nat.mul_assoc 2 A] at hf
  rw [z.angle_ticks,Nat.mul_assoc 2 A]
  omega

end AH.Census.Group.Trio
