module

public import Pairing.MosaicRegion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The physical distance needed for a lost path and the extra scan ring -/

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
local notation "π₂" => A.locate g o (4*w)

open Census.Group.Heat
variable {K j : ℕ} {S : Finset C} {H : ℝ} [NeZero w]
local notation "x₀" => (m:ℝ)
local notation "y₀" => Real.sqrt x₀
local notation "a₀" => (w:ℝ)
local notation "𝑎₄" => area π₂ d'

def pad (m : ℕ) := ⌈64*Real.sqrt (m:ℝ)⌉₊

variable (h : Mesh L n (4*w)) (hd : Measure d') (hi : ∀ a b, d' a b ≤ d a b)
omit [NeZero w]
include h hd hi

theorem extend (hx : x ∈ 𝑎₄ r c) (hy : (mileage g (y-x):ℝ) ≤ ↑(k*(4*w))) :
    y ∈ 𝑎₄ (r+k) c := by
  have h₁ := A.coarse g o h (miles_inBox g hy) (r := k) le_rfl
  rw [Nat.add_comm]
  exact in_area.mpr ((hd.tri _ _ _).trans
    (Nat.add_le_add ((hd.symm ..).trans_le ((hi ..).trans h₁)) (in_area.mp hx)))

theorem extend_one (hx : x ∈ 𝑎₄ r c) (hy : mileage g (y-x) ≤ 1) :
    y ∈ 𝑎₄ (r+1) c :=
  A.extend g o h hd hi hx (Nat.cast_le.mpr
    (hy.trans (by rw [Nat.one_mul]; exact h.pos)))

theorem crossing_length (hx : x ∈ 𝑎₄ r c)
    (hy : y ∉ 𝑎₄ (r+pad m) c) : 256*a₀*y₀ ≤ (mileage g (y-x):ℝ) := by
  refine le_trans ?_ (le_of_not_ge fun hn => hy (A.extend g o h hd hi hx hn))
  push_cast
  have he := mul_le_mul_of_nonneg_right (Nat.le_ceil (64*y₀)) (show 0 ≤ 4*a₀ by positivity)
  unfold pad
  linarith only [he]

end Atlas

end AH.Mosaic
