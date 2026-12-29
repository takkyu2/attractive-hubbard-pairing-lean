module

public import Pairing.HeatDecay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Independent steps with prescribed asymmetric directional rates -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)

def intensity (r : Dir I → ℝ) := ∑ j, r j

def chance (r : Dir I → ℝ) (t : ℝ) (v : Option (Dir I)) :=
  Real.exp (-(intensity r)*t) * v.elim 1 (fun j => t*r j)

theorem chance_nn (hr : ∀ j, 0 ≤ r j) (ht : 0 ≤ t) (v : Option (Dir I)) :
    0 ≤ chance r t v := by
  unfold chance
  apply mul_nonneg (Real.exp_pos _).le
  cases v
  · exact zero_le_one
  exact mul_nonneg ht (hr _)

theorem chance_sum (r : Dir I → ℝ) (t : ℝ) :
    ∑ v, chance r t v = Real.exp (-(intensity r)*t)*(1+t*intensity r) := by
  simp only [chance,Fintype.sum_option,Option.elim,← Finset.mul_sum,intensity]

theorem subprob (r : Dir I → ℝ) (t : ℝ) : ∑ v, chance r t v ≤ 1 := by
  rw [chance_sum,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one,
    add_comm,mul_comm t]
  exact Real.add_one_le_exp _

theorem plain_chance (t : ℝ) (v : Option (Dir I)) :
    chance (fun _ => 1) t v = poisson t v := by
  have he : intensity (fun _ : Dir I => 1) = 2*d₀ := by simp [intensity,mul_comm]
  cases v <;> simp [chance,he,poisson]

variable [Fintype B] {u : B → ℝ}

def law (r : Dir I → ℝ) (u : B → ℝ) (w : Word B I) :=
  ∏ b, chance r (u b) (w b)

def massAt (δ : I → X) (r : Dir I → ℝ) (u : B → ℝ) (y : X) :=
  ∑ w, if dest δ w = y then law r u w else 0

theorem law_nn (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b) (w : Word B I) :
    0 ≤ law r u w := prod_nonneg fun _ _ => chance_nn hr (hu _) _

theorem massAt_nn (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b) (y : X) :
    0 ≤ massAt δ r u y := sum_nonneg fun _ _ => by split; exact law_nn hr hu _; exact le_rfl

theorem law_le (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b) : ∑ w, law r u w ≤ 1 := by
  unfold law
  rw [← Fintype.prod_sum (κ := fun _ : B => Option (Dir I)) (f := fun b => chance r (u b))]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => chance_nn hr (hu _) _)
    (fun _ _ => subprob r _)

theorem plain (u : B → ℝ) (w : Word B I) :
    law (fun _ => 1) u w = run u (0 : I → ℝ) w := by
  have he (v : Option (Dir I)) : direction (0 : I → ℝ) v = 0 := by
    rcases v with _|⟨i,b⟩
    · rfl
    simp [direction,AH.offset]
  simp only [law,plain_chance,run,tilt,he,Real.exp_zero,mul_one]

end AH.Census.Group.Heat.Motion
