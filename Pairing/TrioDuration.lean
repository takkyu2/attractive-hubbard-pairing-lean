module

public import Pairing.TrioPin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Per-window time budgets at the smoothing and observation scales -/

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

variable {w : ℕ}
local notation "𝕒₃" => (spanUnits σ)
local notation "𝔸₃" => (blockUnits w σ)
local notation "𝔻₃" => (flank A a)

variable {F} (z : F.Aligned A K q W m k) (v₀ : Views F i j k A a)
local notation "𝕎₈" => (z.partition (flank_eq v₀.room))

theorem Views.duration_at (hl : 1 ≤ ϱ₀) (hh : ϱ₀ ≤ 4/3)
    (hw : w*w ≤ 𝔻₃) (hs : 1 ≤ σ) (ha : a = spanUnits σ) :
    let v := 𝕎₈
    let time := 𝔗₃
    (2*σ^2 ≤ ∑ j, time (v.first j)) ∧ (∑ j, time (v.first j)) ≤ 4*σ^2 ∧
    (2*σ^2 ≤ ∑ j, time (v.second j)) ∧ (∑ j, time (v.second j)) ≤ 4*σ^2 ∧
    ((w:ℝ)^2 ≤ ∑ j, time (v.early j)) ∧ ((w:ℝ)^2 ≤ ∑ j, time (v.late j)) := by
  dsimp only
  obtain ⟨h₁,h₂,h₃,h₄⟩ := z.times (τ := τ) (flank_eq v₀.room)
  rw [h₁,h₂,h₃,h₄]
  have he := half_time hs hl hh
  rw [← ha] at he
  have h₅ : (w:ℝ)^2 ≤ (𝔻₃:ℝ) := by rw [sq]; exact_mod_cast hw
  have h₆ := h₅.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hl)
  exact ⟨he.1,he.2,he.1,he.2,h₆,h₆⟩

theorem Aligned.production [NeZero w] {F : Trio n p}
    (z : F.Aligned (blockUnits w σ) K q W m k) (hf : Focus i j q)
    (hs : 1 ≤ σ) :
    Nonempty (Views F i j k 𝔸₃ 𝕒₃) := by
  exact z.triple hf ((Nat.le_add_left _ _).trans (block_units w hs).2)
    (flank_size hs).2

end AH.Census.Group.Trio
