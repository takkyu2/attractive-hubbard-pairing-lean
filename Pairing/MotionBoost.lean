module

public import Pairing.MotionNear
public import Pairing.StopPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact tilting for a test of a jump or of its directed increment -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}

def boost (r : Dir I → ℝ) (F : Dir I → ℝ) (j : Dir I) := r j * Real.exp (F j)
def gain (r : Dir I → ℝ) (F : Dir I → ℝ) := intensity (boost r F) - intensity r
def score (F : Dir I → ℝ) (v : Option (Dir I)) := v.elim 0 F

variable {F : Dir I → ℝ}

theorem boost_eq (r F : Dir I → ℝ) (t : ℝ) (v : Option (Dir I)) :
    chance r t v * Real.exp (score F v - t * gain r F) = chance (boost r F) t v := by
  have e : Real.exp (-(intensity r)*t) * Real.exp (score F v - t*gain r F) =
      Real.exp (-(intensity (boost r F))*t) * Real.exp (score F v) := by
    rw [← Real.exp_add,← Real.exp_add,gain]
    congr 1
    ring
  rw [chance,chance,mul_right_comm,e]
  cases v
  · simp [score]
  simp only [score,Option.elim,boost]
  ring

theorem compensated (hr : ∀ j, 0 ≤ r j) (ht : 0 ≤ t) (h : gain r F ≤ q) :
    ∑ v, chance r t v * Real.exp (score F v - t*q) ≤ 1 := by
  apply le_trans _ (subprob (boost r F) t)
  refine sum_le_sum fun v _ => ?_
  rw [← boost_eq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h ht))) (chance_nn hr ht _)

theorem gain_le (hr : ∀ j, 0 ≤ r j) (hf : ∀ j, |F j| ≤ 1) :
    gain r F ≤ ∑ j, r j * (F j + (F j)^2) := by
  rw [gain,intensity,intensity,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [boost,← mul_sub_one]
  exact mul_le_mul_of_nonneg_left (by linarith only
    [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hf j))).2]) (hr j)

omit [Fintype I] in
theorem boost_rate (hr : ∀ j, 1/2 ≤ r j) (hf : ∀ j, |F j| ≤ 1/2) (j : Dir I) :
    1/4 ≤ boost r F j := by
  have he : 1/2 ≤ Real.exp (F j) := by
    linarith only [(abs_le.mp (hf j)).1,Real.add_one_le_exp (F j)]
  exact le_trans (by norm_num : (1:ℝ)/4 ≤ (1/2)*(1/2))
    (mul_le_mul (hr j) he (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/2).trans (hr j)))

end AH.Census.Group.Heat.Motion
