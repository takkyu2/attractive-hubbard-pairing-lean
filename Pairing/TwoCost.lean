module

public import Pairing.PickPlain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Two independent motion tests at a seed -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {σ : ℝ}
local notation "d₀" => (Fintype.card I:ℝ)
variable {N : Type} [Fintype N] [Fintype B] {u : B → ℝ} {v : N → ℝ}
    {P : Word B I → Prop} {Q : Word N I → Prop} {A D : ℝ}
local notation "one₁" => (fun _ : Dir I => (1:ℝ))
local notation "c₁" => Heat.price I (∑ b, u b) (Heat.bias σ)
local notation "c₂" => Heat.price I (∑ b, v b) (Heat.bias σ)

theorem joint_failure (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b)
    (hp : restricted one₁ u (fun w => ¬P w) ≤ A)
    (hq : restricted one₁ v (fun w => ¬Q w) ≤ D) :
    squareMean I u v (fun m n => if ¬(P m ∧ Q n) then 1 else 0) ≤ A+D := by
  have hr (j : Dir I) : 0 ≤ one₁ j := zero_le_one
  refine le_trans ?_ (add_le_add ((mul_le_of_le_one_right
    (restricted_nn hr hu (fun w => ¬P w)) (law_le hr hv)).trans hp)
    ((mul_le_of_le_one_left (restricted_nn hr hv (fun w => ¬Q w)) (law_le hr hu)).trans hq))
  simp only [squareMean,restricted,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib,plain]
  rw [sum_comm]
  apply sum_le_sum
  intro n _
  apply sum_le_sum
  intro m _
  have := mul_nonneg (run_nn hu (0 : I → ℝ) m) (run_nn hv (0 : I → ℝ) n)
  by_cases h : P m <;> by_cases h' : Q n <;> simp [h,h',this]

theorem plain_penalty (hs : 1 ≤ σ) (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b)
    (ht : (∑ b, u b)+(∑ b, v b) ≤ 8*σ^2) :
    Heat.penalty I u v (Heat.bias σ) ≤ c₁*c₂*Real.exp (8*d₀) := by
  have hσ : 0 < σ := lt_of_lt_of_le zero_lt_one hs
  have he := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 4*d₀*(Heat.bias σ)^2)
  rw [show 8*σ^2*(4*d₀*(Heat.bias σ)^2) = 8*d₀ by unfold Heat.bias; field_simp; ring] at he
  rw [fix_penalty]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
    (mul_nonneg (Heat.price_pos ..).le (Heat.price_pos ..).le)
  have h₁ : 0 ≤ ∑ b, u b := sum_nonneg fun b _ => hu _
  have h₂ : 0 ≤ ∑ b, v b := sum_nonneg fun b _ => hv _
  unfold Heat.price
  apply le_trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp
    (by positivity : 0 ≤ (∑ b, u b)*(2*d₀*(Heat.bias σ)^2))))
    (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (Real.one_le_exp (by positivity))))

end AH.Census.Group.Heat.Motion
