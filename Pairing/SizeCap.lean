module

public import Pairing.SizeRare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A vanishing upper bound for contact with each individual partner -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
local notation "d₀" => (Fintype.card I:ℝ)
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "x₀" => (m:ℝ)

local notation "Γ₇" => regime I m σ
local notation "w₇" => runway I m σ
local notation "a₇" => (w₇)^2
local notation "R₇" => ((m:ℝ)^2 * w₇)

def baseRing (I : Type) [Fintype I] := nearMass I (8*threshold I+1+1+1)

def smallFee (I : Type) [Fintype I] (m : ℕ) :=
  if Fintype.card I = 2 then
    (scaleCost I * (2*(Real.log 4 + 2)) / baseRing I) / (fourth m)^3
  else
    ((1+8*(Fintype.card I:ℝ))/(m:ℝ)^8 + 60/(m:ℝ)^7) * scaleCost I * 48 /
      Real.exp (-(2*(Fintype.card I:ℝ))*1)

theorem smallFee_zero (I : Type) [Fintype I] : Tendsto (smallFee I) atTop (𝓝 0) := by
  have h (c : ℝ) (j : ℕ) (hj : j ≠ 0) :
      Tendsto (fun m : ℕ => c/(m:ℝ)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hj).comp tendsto_natCast_atTop_atTop)
  unfold smallFee
  by_cases hd : Fintype.card I = 2
  · simp only [hd,↓reduceIte]
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp fourth_top)
  simp only [hd,↓reduceIte]
  have hh := (((h (1+8*(Fintype.card I:ℝ)) 8 (by norm_num)).add (h 60 7 (by norm_num))).mul_const
    (scaleCost I)).mul_const 48
  simpa using hh.div_const (Real.exp (-(2*(Fintype.card I:ℝ))*1))

theorem smallFee_nn (hm : 1 ≤ x₀) : 0 ≤ smallFee I m := by
  have := scaleCost_pos I
  have hp : 0 < baseRing I := near_pos _ _
  have hl := zero_lt_one.trans_le (fourth_large hm)
  have hh := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  unfold smallFee
  split <;> positivity

variable (h : Broad I m σ D)
include h

theorem Broad.divisor_pos : 0 < divisor I Γ₇ := by
  unfold divisor
  split
  · exact mul_pos h.positive (near_pos I _)
  exact Real.exp_pos _

theorem Broad.logarithm (hd : d₁ = 2) (ht : T ≤ 4*σ^2) :
    Real.log (max a₇ T) - Real.log a₇ ≤ Real.log 4 + 2*fourth m := by
  have hs := h.window.positive
  have hm := h.positive
  have ha := pow_le_pow_left₀ h.pos.le h.high 2
  have hx : max a₇ T ≤ 4*σ^2 := max_le (by linarith only [ha,sq_nonneg σ]) ht
  have ht₀ : 0 < max a₇ T := (pow_pos h.pos 2).trans_le (le_max_left ..)
  refine (sub_le_sub (Real.log_le_log ht₀ hx) (le_refl (Real.log a₇))).trans_eq ?_
  rw [runway,ite_eq_left hd,Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    Real.log_pow,Real.log_div hs.ne' (by positivity),Real.log_exp]
  push_cast
  ring

theorem Broad.fee (ht : T ≤ 4*σ^2) :
    ceilingFee I Γ₇ a₇ T / divisor I Γ₇ ≤ smallFee I m := by
  have hm := h.positive
  have hb : 0 < baseRing I := near_pos _ _
  by_cases hd : d₁ = 2
  · rw [ceilingFee,ite_eq_left hd,divisor,ite_eq_left hd,smallFee,ite_eq_left hd,logCost]
    change _ / (x₀*baseRing I) ≤ _
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.logarithm hd ht) (by norm_num)) (scaleCost_pos I).le)
      (by positivity : 0 ≤ x₀*baseRing I)).trans ?_
    have hz := fourth_large h.unit
    have hp := zero_lt_one.trans_le hz
    have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    have hc := scaleCost_pos I
    rw [← fourth_pow m,show (4:ℕ) = 1+3 by rfl,pow_add,pow_one]
    have hh : Real.log 4 + 2*fourth m ≤ (Real.log 4+2)*fourth m :=
      by linarith only [le_mul_of_one_le_right hl hz]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hh (by norm_num)) hc.le) (by positivity :
      0 ≤ fourth m * fourth m ^ 3 * baseRing I)).trans_eq ?_
    field_simp
  rw [ceilingFee,ite_eq_right hd,divisor,ite_eq_right hd,smallFee,ite_eq_right hd,rootCost,
    Real.sqrt_sq h.pos.le,runway,ite_eq_right hd]
  apply le_of_eq
  simp only [regime]
  congr 1
  field_simp
  ring

end AH.Census.Group.Heat.Motion
