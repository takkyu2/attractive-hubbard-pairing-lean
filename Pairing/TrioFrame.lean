module

public import Pairing.TrioPortion
public import Pairing.TrioAccuracy
public import Pairing.TrioCoarse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Four blocks measured in common coarse time units -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins
local notation "N₇" => side n

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "ϱ₀" => (τ/(side m:ℝ))
local notation "ℓ₀" => (runLength A)

local notation "𝓛₁" => (F.cut i false)
local notation "𝓡₁" => (F.cut j true)
local notation "𝓐₁" => (Focus i j q)

variable {c d r s : ℕ}
local notation "𝔗₃" => Heat.ticks 𝓓₇ τ

local notation "𝕎₁" => (Heat.Windows (Slot (a*q)) (Slot (b*q)) (Slot (c*q)) (Slot (d*q)) (Slot p))
local notation "𝕎₂" => (p = c*q+((a*q+b*q)+d*q))
local notation "𝕎₃" => (F.offset+(c+a)*k)
local notation "𝕎₄" => (runLength A = c+((a+b)+d))

variable {F} (z : F.Aligned A K q W m k)
include z

theorem Aligned.slice_time {f : Slot (r*q) → Slot p} (hf : RangeAt f s) :
    ∑ j, 𝔗₃ (f j) = (r:ℝ)*ϱ₀ := by
  rw [F.period_time hf,z.cycle,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by
    have := z.counts.many; positivity : (q:ℝ) ≠ 0)]

theorem Aligned.decompose (h : 𝕎₄) : 𝕎₂ := by
  rw [z.total,periods,h]
  simp only [Nat.add_mul]

def Aligned.partition (z : F.Aligned A K q W m k) (h : 𝕎₄) : 𝕎₁ :=
  Trio.divide (z.decompose h)

theorem Aligned.mid (h : 𝕎₄) (hu : u.val = 𝕎₃) :
    MidClock (z.partition h) 𝓓₇ u := by
  refine F.divide_mid (z.decompose h) ?_
  rw [← Nat.add_mul,Nat.mul_assoc,z.period,hu]

theorem Aligned.internal (h : 𝕎₄) (h₁ : 3 ≤ c) (h₂ : 3 ≤ d) (hi : 𝓐₁) :
    (𝓛₁).val < 𝕎₃ ∧ 𝕎₃ < (𝓡₁).val := by
  have hl := z.left hi
  have hr := z.right hi
  rw [z.width] at hr
  have he := z.short_edge
  have hp := F.pos
  have ha := Nat.mul_le_mul_right k (show 3 ≤ c+a by omega)
  have hb := Nat.mul_le_mul_right k (show c+a+3 ≤ ℓ₀ by omega)
  rw [Nat.add_mul (c+a)] at hb
  omega

theorem Aligned.face (h : 𝕎₄) (h₁ : 3 ≤ c) (h₂ : 3 ≤ d) :
    ∃ u : Fin N₇, u.val = 𝕎₃ := by
  obtain ⟨i,j,hi⟩ := z.aim
  exact ⟨⟨_,(z.internal h h₁ h₂ hi).2.trans (F.cut j true).isLt⟩,rfl⟩

end AH.Census.Group.Trio
