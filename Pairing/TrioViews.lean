module

public import Pairing.HeatView
public import Pairing.TrioFlank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single partition identifies the same jumps from either endpoint -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "ϱ₀" => (τ/(side m:ℝ))

variable {c d r s : ℕ}
local notation "𝔗₃" => Heat.ticks 𝓓₇ τ

local notation "𝕎₄" => (runLength A = c+((a+b)+d))

variable {w : ℕ}

variable {F} (z : F.Aligned A K q W m k)
local notation "𝕋₄" => (F.offset+c*k)
local notation "𝕋₅" => (F.offset+(c+(a+b))*k)
include z

theorem Aligned.front (h : 𝕎₄) (hu : u.val = 𝕋₄) :
    MidClock (z.partition h).before 𝓓₇ u := by
  have ht : u.val = F.offset+(c*q)*F.period := by rw [Nat.mul_assoc,z.period,hu]
  have he := z.decompose h
  apply Heat.Windows.before_mid <;> intro j <;> rw [ht]
  · exact F.after_block (divide_first he) le_rfl j
  · exact F.after_block (divide_second he) (by omega) j
  · exact F.before_block (divide_early he) (by omega) j
  · exact F.after_block (divide_late he) (by omega) j

theorem Aligned.back (h : 𝕎₄) (hu : u.val = 𝕋₅) :
    MidClock (z.partition h).afterView 𝓓₇ u := by
  have ht : u.val = F.offset+(c*q+(a*q+b*q))*F.period := by
    rw [← Nat.add_mul,← Nat.add_mul,Nat.mul_assoc,z.period,hu]
  have he := z.decompose h
  apply Heat.Windows.after_mid <;> intro j <;> rw [ht]
  · exact F.before_block (divide_first he) (by omega) j
  · exact F.before_block (divide_second he) (by omega) j
  · exact F.before_block (divide_early he) (by omega) j
  · exact F.after_block (divide_late he) le_rfl j

theorem Aligned.times (h : 𝕎₄) :
    (∑ j, 𝔗₃ ((z.partition h).first j)) = (a:ℝ)*ϱ₀ ∧
    (∑ j, 𝔗₃ ((z.partition h).second j)) = (b:ℝ)*ϱ₀ ∧
    (∑ j, 𝔗₃ ((z.partition h).early j)) = (c:ℝ)*ϱ₀ ∧
    (∑ j, 𝔗₃ ((z.partition h).late j)) = (d:ℝ)*ϱ₀ :=
  ⟨z.slice_time (divide_first (z.decompose h)),z.slice_time (divide_second (z.decompose h)),
    z.slice_time (divide_early (z.decompose h)),z.slice_time (divide_late (z.decompose h))⟩

end AH.Census.Group.Trio
