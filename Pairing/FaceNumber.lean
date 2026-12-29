module

public import Pairing.FaceTransfer
public import Pairing.CountLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Upper and lower discrepancies in occupation counts on any family of sites -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Filter Topology

variable {n m : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
    (e : J ↪ X) (Q : Bits J → Prop) {δ : I → X} {l k ε t U μ β : ℝ}
    {a : Coord n} {S : Finset (Coord n)}

open AH.Census.Group
variable {b : Bin n} {z : State J n} {R : Tape n J} {x y : Bits J} {r u v : ℝ}
local notation "j₃" => (Fintype.card J:ℝ)

def tallyBits (x : Bits J) : ℝ := ∑ j, bit (x j)

theorem counted (x : Bits J) :
    tallyBits x = ((univ.filter fun j => x j).card:ℝ) := by
  rw [tallyBits]
  simp only [bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem discrepancy (x y : Bits J) :
    |tallyBits x - tallyBits y| ≤ ((misses x y).card:ℝ) := by
  rw [tallyBits,tallyBits,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have h (j : J) : |bit (x j)-bit (y j)| =
      (if x j ≠ y j then (1:ℝ) else 0) := by
    cases hx : x j <;> cases hy : y j <;> norm_num [bit]
  simp only [h,← sum_filter,sum_const,nsmul_eq_mul,mul_one,misses,le_refl]

def low (ρ : ℝ) (x : Bits J) := tallyBits x ≤ ρ*Fintype.card J/10^20
def poor (ρ : ℝ) (x : Bits J) := tallyBits x ≤ ρ*Fintype.card J/10^19
def high (ρ : ℝ) (x : Bits J) := 10^12*ρ*Fintype.card J ≤ tallyBits x
def rich (ρ : ℝ) (x : Bits J) := 10^11*ρ*Fintype.card J ≤ tallyBits x

variable {ρ : ℝ}

theorem low_gap (x y : Bits J) (hx : low ρ x) (hy : ¬poor ρ y) :
    ρ/10^20*j₃ ≤ ((misses x y).card:ℝ) := by
  unfold low at hx
  unfold poor at hy
  linarith only [hx,lt_of_not_ge hy,(abs_le.mp (discrepancy x y)).1,
    Nat.cast_nonneg (α := ℝ) (misses x y).card]

theorem high_gap (x y : Bits J) (hx : high ρ x) (hy : ¬rich ρ y) :
    ρ/10^20*j₃ ≤ ((misses x y).card:ℝ) := by
  unfold high at hx
  unfold rich at hy
  linarith only [hx,lt_of_not_ge hy,(abs_le.mp (discrepancy x y)).2,
    Nat.cast_nonneg (α := ℝ) (misses x y).card]

end AH.Census.Face
