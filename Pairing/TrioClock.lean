module

public import Pairing.TrioFocus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical exchange time per strip, period and static bin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓢₇" => F.full.indices

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "q₀" => (q:ℝ)
local notation "κ₁" => (k:ℝ)
local notation "δ₈" => (dt (side n)*τ)
local notation "ϱ₀" => (τ/(side m:ℝ))
local notation "ℓ₀" => (runLength A)
local notation "𝔏₀" => (bottom q W)

local notation "𝓔₀" => (F.edge:ℝ)
local notation "𝓟₀" => (F.period:ℝ)

local notation "𝓛₁" => (F.cut i false)
local notation "𝓡₁" => (F.cut j true)
local notation "𝓐₁" => (Focus i j q)

variable {F} (z : F.Aligned A K q W m k)
include z

theorem Aligned.unit : κ₁*δ₈ = ϱ₀ := by
  have hk := z.pos
  unfold dt
  rw [z.mesh,Nat.cast_mul]
  field_simp

theorem Aligned.cycle : 𝓟₀*δ₈ = ϱ₀/q₀ := by
  have hq : q₀ ≠ 0 := by have := z.counts.many; positivity
  rw [eq_div_iff hq,mul_comm _ q₀,← mul_assoc,← Nat.cast_mul,z.period,z.unit]

theorem Aligned.edge_time : 2*𝓔₀*δ₈ = ϱ₀*𝔏₀ := by
  have hq := z.counts.many
  have hw : 0 < W := by have := z.counts.long; omega
  have he := z.unit (τ := τ)
  rw [z.divide,denom] at he
  simp only [Nat.cast_mul,Nat.cast_ofNat] at he
  rw [← he,bottom]
  field_simp

theorem Aligned.full : duration 𝓢₇ τ = (ℓ₀:ℝ)*ϱ₀ := by
  rw [F.full_time,z.width,Nat.cast_mul,mul_assoc,z.unit]

theorem Aligned.shift (h : 𝓐₁) :
    duration 𝓢₇ τ = (((𝓡₁).val:ℝ)-(𝓛₁).val-L)*δ₈+4*ϱ₀+(2*𝓔₀+(L:ℝ))*δ₈ := by
  have he : ((p*F.period:ℕ):ℝ)+(𝓛₁).val = (𝓡₁).val+4*κ₁+2*𝓔₀ := by
    exact_mod_cast z.residual h
  rw [F.full_time,← z.unit]
  linarith only [congrArg (fun x : ℝ => x*δ₈) he]

end AH.Census.Group.Trio
