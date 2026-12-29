module

public import Pairing.TrioClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One scale for the bin-length cutoff and the simultaneous stationarity test -/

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
local notation "κ₀" => ((2:ℝ)^K)
local notation "q₀" => (q:ℝ)
local notation "ω₀" => (W:ℝ)
local notation "δ₈" => (dt (side n)*τ)
local notation "ϱ₀" => (τ/(side m:ℝ))
local notation "ℓ₀" => (runLength A)
local notation "𝓑₀" => (schedule A)
local notation "𝔏₀" => (bottom q W)

local notation "𝓔₀" => (F.edge:ℝ)
local notation "𝓟₀" => (F.period:ℝ)

variable {F} (z : F.Aligned A K q W m k)
include z

theorem Aligned.tiny (ht : 0 ≤ τ) (hh : ϱ₀ ≤ 4/3) :
    κ₀^2 * duration (𝓢₇ ∩ F.reserved) τ ≤ 1 := by
  have hw : 0 < W := by have := z.counts.long; omega
  have hq : 1 ≤ q₀ := by exact_mod_cast z.counts.many
  have he : 4*κ₀^2*p ≤ ω₀ := by
    exact_mod_cast (show 4*(2^K)^2*p ≤ W by rw [z.total]; exact z.counts.edge)
  apply F.static_time ht
  rw [mul_assoc _ (2*𝓔₀),z.edge_time,bottom,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    div_le_one (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) W)
  have h₂ := mul_le_mul_of_nonneg_left (show ϱ₀ ≤ 2 by linarith only [hh])
    (by positivity : 0 ≤ κ₀^2*p)
  linarith only [h₁,h₂,he]

theorem Aligned.band (ht : 0 ≤ τ) (hl : 1 ≤ ϱ₀) (hh : ϱ₀ ≤ 4/3) :
    Band 𝓢₇ (fun _ : Unit => 𝓓₇) τ 𝓑₀ 𝔏₀ κ₀ := by
  have hδ : 0 ≤ δ₈ := by unfold dt; positivity
  refine F.band ht (by positivity) ?_ ?_ ?_
  · rw [← F.full_time,z.full,schedule,mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (Nat.cast_nonneg _)
  · rw [z.edge_time]
    exact le_mul_of_one_le_left z.counts.rate.1.le hl
  have hc : 2*(F.core:ℝ) ≤ 𝓟₀ := by
    exact_mod_cast (Nat.le_add_left (2*F.core) (4*F.edge))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hδ) (by positivity)).trans ?_
  have hq := z.counts.many
  have hb : κ₀ ≤ 4*(ℓ₀:ℝ)*q₀ := by
    rw [mul_assoc]
    exact_mod_cast z.counts.high
  rw [z.cycle,schedule]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [mul_assoc (4*(ℓ₀:ℝ)),mul_div_cancel₀ _ (by positivity : q₀ ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) ℓ₀)]

end AH.Census.Group.Trio
