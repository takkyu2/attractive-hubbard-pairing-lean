module

public import Pairing.TieDecay
public import QXY.Weights
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Summable Gaussian reference laws for the integer packets -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function

variable {I Y C E : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {l l' : I → C} {b : Y → C}

variable {n h m R k : ℕ} {j c u : ℤ} {ε δ b ζ : ℝ}

open QXY.Ray

def tail (ζ : ℝ) (u : ℤ) := Real.exp (-ζ*(u:ℝ)^2)
def theta (ζ : ℝ) := ∑' u, tail ζ u

theorem tail_weight (hz : 0 < ζ) : Weight (tail ζ) := by
  refine ⟨fun z => (Real.exp_pos _).le,?_⟩
  have ht := Real.summable_exp_nat_mul_of_ge (f := fun i => (i:ℝ)^2) (neg_lt_zero.mpr hz)
    (fun i => by
      cases i with
      | zero => norm_num
      | succ i =>
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) i])
  apply Summable.of_nat_of_neg
  · simpa only [tail,Int.cast_natCast] using ht
  simpa only [tail,Int.cast_neg,Int.cast_natCast,neg_sq] using ht

theorem theta_one (hz : 0 < ζ) : 1 ≤ theta ζ := by
  have h := (tail_weight hz).sum.le_tsum 0 (fun j _ => (tail_weight hz).nn j)
  rwa [show tail ζ 0 = 1 by simp [tail,sq]] at h

theorem bell_weight (h : ℕ) (hz : 0 < ζ) : Weight (bell h ζ) :=
  ⟨fun _ => (bell_pos ..).le, (tail_weight hz).sum.div_const _⟩

theorem packet_weight (n h : ℕ) (δ : ℝ) (hz : 0 < ζ) (c : ℤ) :
    Weight (packet n h δ ζ c) := by
  let a := Real.log (coeff n c) - 2*δ + |slope n c|^2/(2*ζ) - Real.log (normal h ζ)
  refine ⟨fun _ => (packet_pos ..).le, Summable.of_nonneg_of_le (fun _ =>
    (packet_pos ..).le) ?_ ((tail_weight (half_pos hz)).sum.mul_left (Real.exp a))⟩
  intro z
  rw [tail,← Real.log_le_log_iff (packet_pos ..) (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
    packet_log,← Real.exp_add,Real.log_exp]
  unfold a
  linarith [young (x := z) (y := slope n c) hz le_rfl]

theorem bell_outer (hz : 0 < ζ) (hu : (k:ℤ) ≤ |u|) (h : ℕ) :
    bell h ζ u ≤ Real.exp (-(ζ/2)*(k:ℝ)^2)*tail (ζ/2) u := by
  refine le_trans (div_le_self (Real.exp_pos _).le (normal_one h ζ)) ?_
  rw [tail,← Real.exp_add,Real.exp_le_exp]
  have hv : (k:ℝ)^2 ≤ (u:ℝ)^2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (Nat.cast_nonneg k)]; exact_mod_cast hu)
  linarith [mul_le_mul_of_nonneg_left hv hz.le]

end AH.Tie
