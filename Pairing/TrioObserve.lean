module

public import Pairing.TrioSamples
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reusing both test windows at three distinct observation times -/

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

variable {c d r s : ℕ}

variable {w : ℕ}

variable {F} (z : F.Aligned A K q W m k) (v₀ : Views F i j k A a)
local notation "𝕎₈" => (z.partition (flank_eq v₀.room))
local notation "𝕋₇" => v₀.start.row
local notation "𝕋₈" => v₀.middle.row
local notation "𝕋₉" => v₀.finish.row

theorem Views.clocks :
    MidClock (𝕎₈).before 𝓓₇ 𝕋₇ ∧ MidClock 𝕎₈ 𝓓₇ 𝕋₈ ∧
      MidClock (𝕎₈).afterView 𝓓₇ 𝕋₉ :=
  ⟨z.front _ v₀.start.position,z.mid _ v₀.middle.position,z.back _ v₀.finish.position⟩

theorem Views.ordered (ha : 0 < a) (hk : 0 < k) :
    𝕋₇ < 𝕋₈ ∧ 𝕋₈ < 𝕋₉ := by
  rw [Fin.lt_def,Fin.lt_def,v₀.start.position,v₀.middle.position,v₀.finish.position]
  have := Nat.mul_pos ha hk
  simp only [Nat.add_mul]
  omega

def Views.rows (N : ℕ) := F.rows N ∪ {𝕋₇,𝕋₈,𝕋₉}

theorem Views.contains (N : ℕ) : F.rows N ⊆ v₀.rows N := subset_union_left

theorem Views.cost (N : ℕ) : (v₀.rows N).card ≤ p*2*(2*N+1)+3 := by
  refine (card_union_le ..).trans (Nat.add_le_add (F.cost _) ?_)
  refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
  refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
  exact (card_singleton _).le

end AH.Census.Group.Trio
