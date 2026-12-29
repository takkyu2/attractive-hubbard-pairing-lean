module

public import Pairing.TrioDuration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two observed times fit into the full erasure time -/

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
local notation "ℓ₀" => (runLength A)

variable {c d r s : ℕ}
local notation "𝔗₃" => Heat.ticks 𝓓₇ τ

variable {w : ℕ}

variable {F} (z : F.Aligned A K q W m k) (v₀ : Views F i j k A a)
local notation "𝕎₈" => (z.partition (flank_eq v₀.room))

theorem Views.inside (ht : 0 ≤ τ) :
    (∑ j, 𝔗₃ ((𝕎₈).first j))+(∑ j, 𝔗₃ ((𝕎₈).second j)) ≤ duration 𝓢₇ τ := by
  obtain ⟨h₁,h₂,_⟩ := z.times (τ := τ) (flank_eq v₀.room)
  have hh := flank_eq v₀.room
  rw [h₁,h₂,← add_mul,z.full]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show a+a ≤ ℓ₀ by omega)) (by positivity)

end AH.Census.Group.Trio
