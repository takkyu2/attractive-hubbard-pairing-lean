module

public import Pairing.SizeCap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Separating the normalized mesh cost and the scale dependent costs -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
local notation "J₀" => (Fintype.card (Option (Dir I)):ℝ)
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "σ₀" => σ^d₁

local notation "Γ₇" => regime I m σ
local notation "w₇" => runway I m σ
local notation "a₇" => (w₇)^2
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "q₇" => (1/w₇)

variable {j k : ℕ}
local notation "π₇" => (16:ℝ)^d₁
local notation "Y₇" => divisor I Γ₇
local notation "c₇" => costTest I Γ₇ a₇ R₇ σ q₇
local notation "p₇" => penaltyPair I Γ₇ a₇ R₇ q₇ (σ/2) T
local notation "h₇" => Gauge.hops Γ₇

def delay (I : Type) [Fintype I] (m : ℕ) (σ : ℝ) (j : ℕ) :=
  2*(Fintype.card I:ℝ)*(j*((regime I m σ).n*(regime I m σ).hops)+2)*σ^Fintype.card I

def reservePrice (I : Type) [Fintype I] (m : ℕ) :=
  24*Real.exp (-(m:ℝ)) +
  2*(2*(Fintype.card I:ℝ)*Real.exp (-(m:ℝ)))*16^Fintype.card I

def soloPrice (I : Type) [Fintype I] (k m : ℕ) :=
  2*(2*(Fintype.card I:ℝ)*Real.exp (-(m:ℝ)) +
     ((k:ℝ)*Fintype.card (Option (Dir I)))*smallFee I m)*16^Fintype.card I

theorem exclusion_scale (hs : 0 < σ) :
    exclusion I A a R q (σ/2) E * σ₀ = 2*(tail I a q R + E/divisor I A) * π₇ := by
  have he : (8/(σ/2))^d₁ * σ₀ = π₇ := by
    rw [← mul_pow,show (8/(σ/2))*σ = 16 by field_simp; norm_num]
  unfold exclusion
  rw [← add_mul,mul_assoc 2 _ (σ^d₁),mul_assoc,he,mul_assoc]

theorem delay_le (h : j ≤ k) (hs : 0 < σ) :
    delay I m σ j ≤ delay I m σ k := by
  have hn : 0 ≤ h₇ := by simp only [regime]; positivity
  unfold delay
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) le_rfl)
    (by positivity)) (by positivity)

theorem delay_nn (hs : 0 < σ) : 0 ≤ delay I m σ j := by
  simp only [delay,regime]
  positivity

variable (h : Broad I m σ D)
include h

theorem Broad.collective (hd : d₁ ≤ 3) :
    c₇ E η j * σ₀ ≤
      reservePrice I m + delay I m σ j * η + 2*(J₀*E/Y₇)*π₇ := by
  have h₁ := motion_scaled hd h.window
  have h₂ := mul_le_mul_of_nonneg_right h.early (show 0 ≤ π₇ by positivity)
  rw [costTest,add_mul,exclusion_scale h.window.positive,reservePrice,delay]
  linarith only [h₁,h₂]

theorem Broad.individual (ht : T ≤ 4*σ^2) :
    p₇ η k * σ₀ ≤ soloPrice I k m + delay I m σ k * η := by
  have hf := mul_le_mul_of_nonneg_left (h.fee ht) (show 0 ≤ (k:ℝ)*J₀ by positivity)
  rw [← mul_div_assoc] at hf
  have he := mul_le_mul_of_nonneg_right (add_le_add h.early hf) (show 0 ≤ π₇ by positivity)
  rw [penaltyPair,add_mul,exclusion_scale h.window.positive,soloPrice,delay]
  linarith only [he]

end AH.Census.Group.Heat.Motion
