module

public import Pairing.HeatCS
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-sided smoothing for any path observable in the central interval -/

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

def penalty (I : Type) [Fintype I] (s : M → ℝ) (v : N → ℝ) (q : ℝ) :=
  Real.sqrt (price I (∑ m, s m) (2*q) * price I (∑ n, v n) (2*q))

theorem central_cost (hq : 0 ≤ q) (hq' : 2*q ≤ 1)
    (hs : ∀ m, 0 ≤ s m) (hv : ∀ n, 0 ≤ v n)
    (hs' : ∀ m, 2*d₀*s m ≤ 1) (hv' : ∀ n, 2*d₀*v n ≤ 1) (F : Ω) :
    ∑ m, ∑ n, F m n * (run s w₀ m * run v w₀ n) *
      (excursion g q m * excursion g q n) ≤
        Real.sqrt (squareMean I s v F) * penalty I s v q := by
  refine weighted_pair _ _ _ _ (fun m n => mul_nonneg (run_nn hs _ m) (run_nn hv _ n))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_
  · rw [Real.sq_sqrt (squareMean_nn hs hv F)]; exact le_rfl
  rw [penalty,Real.sq_sqrt (mul_nonneg (price_pos I _ _).le (price_pos I _ _).le)]
  apply le_trans _ (mul_le_mul (excursion_sq g hq hq' hs hs') (excursion_sq g hq hq' hv hv')
    (sum_nonneg fun _ _ => mul_nonneg (run_nn hv _ _) (sq_nonneg _)) (price_pos I _ _).le)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro m _
  rw [Finset.mul_sum]
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

def allowance (I : Type) [Fintype I] (u : B → ℝ) (σ q : ℝ) (F : Word M I → Word N I → ℝ) :=
  margin I (∑ a, u (e.early a)) σ q * margin I (∑ c, u (e.late c)) σ q *
    (Real.sqrt (squareMean I (u ∘ e.first) (u ∘ e.second) F) *
      penalty I (u ∘ e.first) (u ∘ e.second) q)

omit [Fintype B] in
theorem allowance_nn (hs : 0 < σ) (hq : 0 < q) (F : Ω) : 0 ≤ allowance e I u σ q F :=
  mul_nonneg (mul_nonneg (margin_pos I _ hs hq).le (margin_pos I _ hs hq).le)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

omit [Fintype B] in
theorem smoothed (hq : 0 < q) (hq' : 2*q ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 0 < σ) (hL : σ ≤ L)
    (ha : σ^2 ≤ ∑ a, u (e.early a)) (hc : σ^2 ≤ ∑ c, u (e.late c))
    (x z y : X) {F : Ω} (hf : ∀ m n, 0 ≤ F m n) :
    ∑ m, ∑ n, F m n * (run u₁ w₀ m * run u₂ w₀ n) *
        (kernel δ u₃ w₀ (z-x-dest δ m) * kernel δ u₄ w₀ (y-z-dest δ n)) ≤
      allowance e I u σ q F * cloud g q z x * cloud g q z y := by
  have hw : q ≤ 1 := le_trans (le_add_of_nonneg_right hq.le : q ≤ q+q)
    (by rw [← two_mul]; exact hq')
  let A₁ := margin I (∑ a, u (e.early a)) σ q
  let A₂ := margin I (∑ c, u (e.late c)) σ q
  have hp : 0 ≤ A₁*A₂ := mul_nonneg (margin_pos I _ hs hq).le (margin_pos I _ hs hq).le
  have hm := central_cost g (s := u₁) (v := u₂) hq.le hq'
    (fun _ => hu _) (fun _ => hu _) (fun _ => hl _) (fun _ => hl _) F
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm hp) (cloud_pos g hq z x).le) (cloud_pos g hq z y).le)
  simp only [Finset.mul_sum,Finset.sum_mul]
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
