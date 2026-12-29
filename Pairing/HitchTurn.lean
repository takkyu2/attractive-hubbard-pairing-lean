module

public import Pairing.HitchBad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A travel allowance chosen before the small relative bridge width -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "x₀" => (m:ℝ)

def fare (I : Type) [Fintype I] (b : ℝ) :=
  Real.sqrt (4*(Fintype.card I:ℝ)*Real.exp (8-b)) * Real.exp (8*(Fintype.card I:ℝ))

theorem fare_zero (I : Type) [Fintype I] : Tendsto (fare I) atTop (𝓝 0) := by
  have h : Tendsto (fun b : ℝ => 8-b) atTop atBot :=
    tendsto_atBot.mpr fun a => (eventually_ge_atTop ((8:ℝ)-a)).mono fun b hb =>
      show 8-b ≤ a by linarith
  have hh := (((Real.tendsto_exp_atBot.comp h).const_mul (4*(Fintype.card I:ℝ))).sqrt).mul_const
    (Real.exp (8*(Fintype.card I:ℝ)))
  rw [mul_zero,Real.sqrt_zero,zero_mul] at hh
  exact hh

variable {b ℓ p π : ℝ}
local notation "f₀" => fill I m
local notation "g₀" => fare I b

theorem low_fare (I : Type) [Fintype I] (c E : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 1 ≤ b ∧ c*Real.exp 1*E*fare I b ≤ ε/2 := by
  have ht := (fare_zero I).const_mul (c*Real.exp 1*E)
  rw [mul_zero] at ht
  exact ((eventually_ge_atTop (1:ℝ)).and (ht.eventually (ge_mem_nhds (half_pos hε)))).exists

theorem fare_bound (hm : 1 ≤ x₀) (hw : 0 < w) (hc : 0 ≤ c)
    (h : c*Real.exp 1*E*g₀ ≤ ε/2)
    (hp' : p ≤ c*w^d₁) (hπ : 0 ≤ π) (hb : π*w^2 ≤ E*f₀)
    (hℓ : ε*f₀*w^d₁ ≤ ℓ*w^2) :
    p*(Real.exp 1*(π*g₀)) ≤ ℓ/2 := by
  have hf : 0 < f₀ := zero_lt_one.trans_le (fill_one hm)
  have hg : 0 ≤ g₀ := by unfold fare; positivity
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hw)
  calc
    _ ≤ c*w^d₁*(Real.exp 1*(π*g₀))*w^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp' (by positivity)) (sq_nonneg _)
    _ = (c*w^d₁*Real.exp 1*g₀)*(π*w^2) := by ring
    _ ≤ (c*w^d₁*Real.exp 1*g₀)*(E*f₀) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (c*Real.exp 1*E*g₀)*(f₀*w^d₁) := by ring
    _ ≤ ε/2*(f₀*w^d₁) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by linarith only [hℓ]

end AH.Census.Group.Heat.Motion
