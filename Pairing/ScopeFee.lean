module

public import Pairing.BlendLoss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Normalizing a test at every point in the displacement net -/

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

variable {j k : ℕ}
local notation "f₈" => ceilingFee I Γ₇ a₇ T

def netLog (I : Type) [Fintype I] (m : ℕ) :=
  if Fintype.card I = 2 then fourth m else 5*(m:ℝ)

def unitMark (I : Type) [Fintype I] :=
  quota I / Real.exp (4*(Fintype.card I:ℝ))

def allowance (I : Type) [Fintype I] (m : ℕ) (σ : ℝ) :=
  unitMark I * divisor I (regime I m σ)

def modifier (I : Type) [Fintype I] (m : ℕ) (σ : ℝ) :=
  2*(netLog I m)^2 / allowance I m σ

variable {Z : ℝ}
local notation "ω₅" => netLog I m
local notation "γ₅" => modifier I m σ
local notation "T₅" => allowance I m σ
local notation "a₅" => unitMark I
local notation "r₅" => (2*(ω₅)^2)

theorem unitMark_pos (I : Type) [Fintype I] : 0 < unitMark I :=
  div_pos (quota_pos _) (Real.exp_pos _)

theorem allowance_eq : Real.exp (4*d₀)*T₅ = permission I m σ := by
  rw [allowance,unitMark,permission,← mul_assoc,mul_div_cancel₀ _ (Real.exp_pos _).ne']

theorem netLog_large (hm : 1 ≤ x₀) : 1 ≤ ω₅ := by
  unfold netLog
  split
  · exact fourth_large hm
  linarith

theorem netLog_top (I : Type) [Fintype I] : Tendsto (netLog I) atTop atTop := by
  unfold netLog
  by_cases hd : Fintype.card I = 2
  · simp only [hd,↓reduceIte]
    exact fourth_top
  simp only [hd,↓reduceIte]
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)

theorem fee_fast : Tendsto (fun m : ℕ => 2*(netLog I m)^2*smallFee I m) atTop (𝓝 0) := by
  by_cases hd : d₁ = 2
  · let C := scaleCost I * (2*(Real.log 4+2)) / baseRing I
    have hh : Tendsto (fun j => (2*C)/fourth j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop fourth_top
    apply hh.congr'
    filter_upwards [nat_event 1] with j hj
    have := zero_lt_one.trans_le (fourth_large hj)
    simp only [smallFee,netLog,hd,↓reduceIte,C]
    field_simp
  let C := (scaleCost I*48) / Real.exp (-(2*d₀)*1)
  have h₁ (c : ℝ) (k : ℕ) (hk : k ≠ 0) :
      Tendsto (fun j : ℕ => c/(j:ℝ)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop)
  have hh := ((h₁ (1+8*d₀) 6 (by norm_num)).add (h₁ 60 5 (by norm_num))).mul_const (50*C)
  rw [zero_add,zero_mul] at hh
  apply hh.congr'
  filter_upwards [nat_event 1] with j hj
  have := zero_lt_one.trans_le hj
  simp only [smallFee,netLog,hd,↓reduceIte,C]
  field_simp
  ring

variable (h : Broad I m σ D)
include h

theorem Broad.allow : 0 < T₅ := mul_pos (unitMark_pos I) h.divisor_pos

theorem Broad.modifier_nn : 0 ≤ γ₅ :=
  div_nonneg (by positivity) h.allow.le

theorem Broad.exponent : γ₅*T₅/2 = (ω₅)^2 := by
  rw [modifier,div_mul_cancel₀ _ h.allow.ne',mul_div_cancel_left₀ _ (by norm_num)]

theorem Broad.screen (ht : T ≤ 4*σ^2) (he : r₅ * smallFee I m ≤ a₅) :
    γ₅ * f₈ ≤ 1 := by
  have hp := (mul_le_mul_of_nonneg_left (h.fee ht) (by positivity : 0 ≤ r₅)).trans he
  rw [← mul_div_assoc,div_le_iff₀ h.divisor_pos] at hp
  rw [modifier,div_mul_eq_mul_div,div_le_one h.allow]
  exact hp

end AH.Census.Group.Heat.Motion
