module

public import Pairing.TrioClockBounds
public import Pairing.TrioAngle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Slack and per-bin step bounds with margins independent of temperature -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins
local notation "𝓢₇" => F.full.indices

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "q₀" => (q:ℝ)
local notation "κ₁" => (k:ℝ)
local notation "δ₈" => (dt (side n)*τ)
local notation "ϱ₀" => (τ/(side m:ℝ))

local notation "𝓔₀" => (F.edge:ℝ)

local notation "𝓛₁" => (F.cut i false)
local notation "𝓡₁" => (F.cut j true)
local notation "𝓐₁" => (Focus i j q)

variable {F} (z : F.Aligned A K q W m k)
include z

theorem Aligned.ticks_le (ht : 0 ≤ τ) (hh : ϱ₀ ≤ 4/3) (x : Slot p) :
    Heat.ticks 𝓓₇ τ x ≤ (4/3)/q₀ := by
  rw [Heat.ticks,F.bin_time]
  have hl : F.extent x.2 ≤ F.period := (F.length_bound x).2.trans
    (Nat.le_add_left _ _)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
    (by unfold dt; positivity : 0 ≤ δ₈)).trans ?_
  rw [z.cycle]
  exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg q)

theorem Aligned.ticks (ht : 0 ≤ τ) (hh : ϱ₀ ≤ 4/3) (hq : 8 ≤ q) (hd : Z ≤ 3) (x : Slot p) :
    2*(Z:ℝ)*Heat.ticks 𝓓₇ τ x ≤ 1 := by
  have hd' : (Z:ℝ) ≤ 3 := by exact_mod_cast hd
  have hq' : 8 ≤ q₀ := by exact_mod_cast hq
  refine (mul_le_mul_of_nonneg_left (z.ticks_le ht hh x) (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_one (by positivity)]
  linarith only [hd',hq']

theorem Aligned.unused (ht : 0 ≤ τ) (hh : ϱ₀ ≤ 4/3) (hl : L ≤ F.edge) :
    (2*𝓔₀+(L:ℝ))*δ₈ ≤ 1 := by
  have hu : 2*(2*𝓔₀+(L:ℝ)) ≤ κ₁ := by
    exact_mod_cast (show 2*(2*F.edge+L) ≤ k by have := z.short_edge; omega)
  have hv := mul_le_mul_of_nonneg_right hu (by unfold dt; positivity : 0 ≤ δ₈)
  linarith only [hv,z.unit (τ := τ),hh]

theorem Aligned.slack (h : 𝓐₁) (ht : 0 ≤ τ) (hh : ϱ₀ ≤ 4/3) (hl : L ≤ F.edge) :
    duration 𝓢₇ τ ≤ (((𝓡₁).val:ℝ)-(𝓛₁).val-L)*δ₈+8 := by
  rw [z.shift (L := L) h]
  linarith only [hh,z.unused ht hh hl]

end AH.Census.Group.Trio
