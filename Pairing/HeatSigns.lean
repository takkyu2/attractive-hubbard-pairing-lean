module

public import Pairing.HeatLift
public import Pairing.HeatEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Optimizing over coordinate signs gives a two-sided spatial exponential envelope -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {ξ : I → ℝ} {t : ℝ}

local notation "d₀" => (Fintype.card I : ℝ)
variable [Fintype B] {u : B → ℝ} {σ : ℝ}
local notation "Θ" => ∑ b, u b

def wind (q : ℝ) (a : I → Bool) (i : I) := if a i then -q else q

omit [Fintype I] in
theorem wind_le {q : ℝ} (hq : 0 ≤ q) (h : q ≤ 1) (a : I → Bool) (i : I) :
    |wind q a i| ≤ 1 := by unfold wind; split <;> simp [abs_of_nonneg hq,h]

theorem cost_wind (q : ℝ) (a : I → Bool) : cost (wind q a) = 2*d₀*q^2 := by
  have he (i : I) : (wind q a i)^2 = q^2 := by unfold wind; split <;> ring
  simp only [cost,he,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem choose_wind (q : ℝ) (s : Word B I) :
    ∃ a : I → Bool, dest (wind q a) s = q * ∑ i, |(rise s i : ℝ)| := by
  refine ⟨fun i => decide ((rise s i : ℝ) < 0),?_⟩
  rw [dot_rise,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : (rise s i : ℝ) < 0
  · simp [wind,h,abs_of_neg h]
  simp [wind,h,abs_of_nonneg (le_of_not_gt h)]

theorem tilted_run (u : B → ℝ) (ξ : I → ℝ) (s : Word B I) :
    run u ξ s = run u (0 : I → ℝ) s * Real.exp (dest ξ s) := by
  have e (v : Option (Dir I)) : direction (0 : I → ℝ) v = 0 := by
    rcases v with _|⟨i,b⟩
    · rfl
    simp [direction,AH.offset]
  simp only [run,tilt,e,Real.exp_zero,mul_one,prod_mul_distrib,dest,Real.exp_sum]

theorem signs_le {q : ℝ} (hq : 0 ≤ q) (hu : ∀ b, 0 ≤ u b) (s : Word B I) :
    run u (0 : I → ℝ) s * Real.exp (q * mileage g (dest δ s)) ≤
      ∑ a : I → Bool, run u (wind q a) s := by
  obtain ⟨a,ha⟩ := choose_wind q s
  refine le_trans ?_ (single_le_sum (f := fun a => run u (wind q a) s)
    (fun _ _ => run_nn hu _ _) (mem_univ a))
  rw [tilted_run u (wind q a),ha]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (miles_le g s) hq)) (run_nn hu _ _)

end AH.Census.Group.Heat
