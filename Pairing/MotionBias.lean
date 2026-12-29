module

public import Pairing.MotionIndex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An exponential tilt around the moving mean for each individual word -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

variable {ξ : I → ℝ}

def wobble (p : I → ℝ) (u : B → ℝ) (w : Word B I) := ∑ i, |dev p u univ w i|

theorem change_word (r : Dir I → ℝ) (u : B → ℝ) (w : Word B I) (ξ : I → ℝ) :
    law r u w * Real.exp (dest ξ w - (∑ b, u b) * gain r (AH.offset ξ)) =
      law (boost r (AH.offset ξ)) u w := by
  rw [dest,Finset.sum_mul,← sum_sub_distrib,Real.exp_sum,law,← prod_mul_distrib,law]
  exact prod_congr rfl fun b _ => boost_eq r (AH.offset ξ) (u b) (w b)

theorem choose_dev (p : I → ℝ) (u : B → ℝ) (w : Word B I) (q : ℝ) :
    ∃ a : I → Bool, dest (wind q a) w =
      q*wobble p u w + (∑ b, u b) * ∑ i, 2*p i*wind q a i := by
  let a (i) := decide (dev p u univ w i < 0)
  refine ⟨a,?_⟩
  have he (i) : wind q a i * dev p u univ w i = q * |dev p u univ w i| := by
    by_cases h : dev p u univ w i < 0
    · simp [wind,a,h,abs_of_neg h]
    simp [wind,a,h,abs_of_nonneg (le_of_not_gt h)]
  rw [dot_rise,wobble,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← he,dev,lifted,elapsed,rise]
  ring

theorem word_boost (hp : ∀ i, |p i| ≤ 1/2) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (w : Word B I) :
    law (drift p) u w * Real.exp (q*wobble p u w) ≤
      Real.exp (Θ*(2*d₀*q^2)) * ∑ a : I → Bool, law (boost (drift p) (AH.offset (wind q a))) u w := by
  have h₁ (a : I → Bool) : ∀ j, 0 ≤ boost (drift p) (AH.offset (wind q a)) j :=
    fun j => mul_nonneg (drift_nn hp j) (Real.exp_pos _).le
  obtain ⟨a,ha⟩ := choose_dev p u w q
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun a => law (boost (drift p) (AH.offset (wind q a))) u w)
      (fun a _ => law_nn (h₁ a) hu _) (mem_univ a)) (Real.exp_pos _).le)
  rw [← change_word,ha,mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (law_nn (drift_nn hp) hu _)
  apply Real.exp_le_exp.mpr
  have he := push_le hp (wind_le hq hq' a)
  rw [ceiling,sum_add_distrib] at he
  have hx := cost_wind q a
  unfold cost at hx
  rw [hx] at he
  linarith only [mul_le_mul_of_nonneg_left he (sum_nonneg (s := univ) fun b _ => hu b)]

end AH.Census.Group.Heat.Motion
