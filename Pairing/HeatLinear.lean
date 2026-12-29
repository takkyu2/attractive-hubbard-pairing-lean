module

public import Pairing.HeatNormalization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear two-sided smoothing preserving sums over seed positions -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I A B C M N : Type} [AddCommGroup X] {δ : I → X}
  {l : ℕ} {D : B → Bin l} {τ : ℝ} [Fintype I] [Fintype B]
  [Fintype M] [Fintype N] [Fintype A] [Fintype C]
  (e : Windows M N A C B) {u : B → ℝ} {q σ : ℝ}

local notation "d₀" => (Fintype.card I : ℝ)
local notation "w₀" => (0 : I → ℝ)
local notation "Ω" => Word M I → Word N I → ℝ
local notation "u₁" => (u ∘ e.first)
local notation "u₂" => (u ∘ e.second)
local notation "u₃" => (u ∘ e.early)
local notation "u₄" => (u ∘ e.late)

variable {L : ℕ} [NeZero L] (g : Grid δ L) {s : M → ℝ} {v : N → ℝ}

def weighted (s : M → ℝ) (v : N → ℝ) (q : ℝ) (F : Ω) :=
  ∑ m, ∑ n, F m n * (run s w₀ m * run v w₀ n) *
    (excursion g q m * excursion g q n)

omit [NeZero L] in
theorem weighted_nn (hs : ∀ m, 0 ≤ s m) (hv : ∀ n, 0 ≤ v n) (q : ℝ)
    {F : Ω} (hf : ∀ m n, 0 ≤ F m n) : 0 ≤ weighted g s v q F := by
  exact sum_nonneg fun m _ => sum_nonneg fun n _ => mul_nonneg
    (mul_nonneg (hf _ _) (mul_nonneg (run_nn hs _ _) (run_nn hv _ _)))
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

def linearCost (u : B → ℝ) (σ q : ℝ) (F : Ω) :=
  margin I (∑ a, u (e.early a)) σ q * margin I (∑ c, u (e.late c)) σ q *
    weighted g (u ∘ e.first) (u ∘ e.second) q F

omit [Fintype B] [NeZero L] in
theorem linearCost_nn (hu : ∀ b, 0 ≤ u b) (hs : 0 < σ) (hq : 0 < q)
    {F : Ω} (hf : ∀ m n, 0 ≤ F m n) : 0 ≤ linearCost e g u σ q F :=
  mul_nonneg (mul_nonneg (margin_pos I _ hs hq).le (margin_pos I _ hs hq).le)
    (weighted_nn g (fun _ => hu _) (fun _ => hu _) q hf)

omit [Fintype B] in
theorem linear_smoothed (hq : 0 < q) (hq' : 2*q ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 0 < σ) (hL : σ ≤ L)
    (ha : σ^2 ≤ ∑ a, u (e.early a)) (hc : σ^2 ≤ ∑ c, u (e.late c))
    (x z y : X) {F : Ω} (hf : ∀ m n, 0 ≤ F m n) :
    ∑ m, ∑ n, F m n * (run u₁ w₀ m * run u₂ w₀ n) *
        (kernel δ u₃ w₀ (z-x-dest δ m) * kernel δ u₄ w₀ (y-z-dest δ n)) ≤
      linearCost e g u σ q F * cloud g q z x * cloud g q z y := by
  have hw : q ≤ 1 := le_trans (le_add_of_nonneg_right hq.le : q ≤ q+q)
    (by rw [← two_mul]; exact hq')
  simp only [linearCost,weighted,Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun m _ => sum_le_sum fun n _ => ?_
  have h₁ := smooth_margin g (u := u₃) hq hw (fun _ => hu _) (fun _ => hl _) hs hL ha z x (dest δ m)
  have h₂ := smooth_margin g (u := u₄) hq hw (fun _ => hu _) (fun _ => hl _) hs hL hc y z (dest δ n)
  rw [cloud_swap g q x z] at h₁
  have hx := kernel_nn (δ := δ) (u := u₃) (fun _ => hu _) w₀ (z-x-dest δ m)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (kernel_nn (u := u₄) (fun _ => hu _) _ _) (hx.trans h₁))
    (mul_nonneg (hf _ _) (mul_nonneg (run_nn (u := u₁) (fun _ => hu _) _ _)
      (run_nn (u := u₂) (fun _ => hu _) _ _)))).trans_eq ?_
  unfold excursion
  simp only [Function.comp_apply]
  ring

end AH.Census.Group.Heat
