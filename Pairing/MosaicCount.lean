module

public import Pairing.MosaicSpread
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A disk of fixed cell radius supports only polynomially many counting translations -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Spectral Census.Group.Heat.Motion Sweep.Panel
namespace Atlas
variable {C : Type} {d : C → C → ℕ} (A : Atlas I C n d)
    (g : Grid δ L) (o : X) {x y : X} {r : ℕ} {R : ℝ}

open Veil Swarm Sweep.Beacon
variable {d' : C → C → ℕ} {B : ℕ} {c : C} {z : X}
variable [NeZero L]

variable [Fintype C] {K ν : ℝ} [NeZero (cell K ν)]
local notation "w₄" => (4*(4*cell K ν):ℕ)
local notation "s₄" => (cell K ν:ℝ)

def reserve (B r : ℕ) : ℝ := (B:ℝ) * (2*(r:ℝ)+1)^4 * 128^3

omit [NeZero L] [Fintype C] [NeZero (cell K ν)] in
theorem reserve_pos (r : ℕ) (hb : 0 < B) : 0 < reserve B r := by
  unfold reserve
  positivity

theorem choices (h : Mesh L n (4*w₄)) (hg : Growth d' B)
    (hd : Fintype.card I ≤ 3) (r : ℕ) (c : C) :
    ((area (A.locate g o (4*w₄)) d' r c).card:ℝ) ≤ reserve B r*s₄^12 := by
  have hs : 1 ≤ s₄ := Nat.one_le_cast.mpr (NeZero.pos (cell K ν))
  have he := Nat.cast_le (α := ℝ) |>.mpr (A.area_le g o h hg r c)
  push_cast at he
  have ht : 2*(4*(4*(4*s₄))) = 128*s₄ := by ring
  rw [ht] at he
  refine he.trans ?_
  unfold reserve
  rw [mul_assoc _ ((128:ℝ)^3)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_right₀ (show 1 ≤ 128*s₄ by linarith) hd).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide)) (by norm_num)

end Atlas

end AH.Mosaic
