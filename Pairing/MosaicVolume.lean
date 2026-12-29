module

public import Pairing.MosaicBuffer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The whole scan fits the permitted polynomial overhead per window -/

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
local notation "𝑑₄" => Fintype.card I

def bulk (B K : ℕ) : ℝ := B*(2*((K:ℝ)+65))^4*8^3

omit [NeZero w] [NeZero L] in
theorem pad_bound (h : 1 ≤ x₀) (K : ℕ) :
    ((K+pad m:ℕ):ℝ)+1 ≤ ((K:ℝ)+66)*y₀ := by
  have hy := sqrt_above (m := m) (c := 1) (by linarith only [h])
  have hh := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg K : (0:ℝ) ≤ K)
  unfold pad
  rw [Nat.cast_add]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ 64*y₀ by positivity),hy,hh]

variable [Fintype C] (h : Mesh L n (4*w)) (hg : Growth d' B)
include h hg

theorem region_size (hd : 𝑑₄ ≤ 3) (hm : 1 ≤ x₀) (hr : r ≤ K+pad m) (c : C) :
    ((𝑎₄ r c).card:ℝ) ≤ bulk B (K+1)*x₀^2*a₀^𝑑₄ := by
  have ht := (Nat.cast_le (α := ℝ)).mpr (A.area_le g o h hg r c)
  push_cast at ht
  have h₁ := pad_bound hm K
  have h₂ := (Nat.cast_le (α := ℝ)).mpr hr
  have he : 2*(r:ℝ)+1 ≤ 2*(((K+1:ℕ):ℝ)+65)*y₀ := by
    push_cast
    linarith only [h₁,h₂]
  refine ht.trans ?_
  rw [show 2*(4*a₀) = 8*a₀ by ring,mul_pow (8:ℝ)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 4)
    (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hd)
      (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow _ y₀,show y₀^4 = x₀^2 by rw [show 4 = 2*2 by rfl,pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg _)]]
  unfold bulk
  ring

end Atlas

end AH.Mosaic
