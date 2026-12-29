module

public import Pairing.ScopeGeom
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous payment for the full menu of net points -/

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

local notation "w₇" => runway I m σ
local notation "R₇" => ((m:ℝ)^2 * w₇)

variable {j k : ℕ}

variable {Z : ℝ}
local notation "ω₅" => netLog I m
local notation "γ₅" => modifier I m σ
local notation "T₅" => allowance I m σ
local notation "k₅" => netRadius I m c
local notation "k₆" => (2*k₅+1:ℕ)
local notation "e₅" => Real.exp ω₅

theorem netLog_lower (hm : 1 ≤ x₀) : fourth m ≤ ω₅ := by
  unfold netLog
  split
  · exact le_rfl
  exact (fourth_le hm).trans (by linarith only [hm])

theorem net_log_event (I : Type) [Fintype I] (c : ℝ) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, c*(j:ℝ)^k ≤ Real.exp (netLog I j) := by
  filter_upwards [nat_event 1,fourth_event c k] with j hj hh
  exact hh.trans (Real.exp_le_exp.mpr (netLog_lower hj))

structure Scanning (I : Type) [Fintype I] (m : ℕ) (c : ℝ) : Prop where
  range : 0 ≤ c
  net : 4*c+3 ≤ Real.exp (netLog I m)
  log : 4*(Fintype.card I:ℝ)+2 ≤ netLog I m
  cap : 2*(netLog I m)^2*smallFee I m ≤ unitMark I

theorem scanning_event (I : Type) [Fintype I] (hc : 0 ≤ c) :
    ∀ᶠ j : ℕ in atTop, Scanning I j c := by
  filter_upwards [net_log_event I (4*c+3) 0,(netLog_top I).eventually
    (eventually_ge_atTop (4*(Fintype.card I:ℝ)+2)),(fee_fast (I := I)).eventually
    (ge_mem_nhds (unitMark_pos I))] with j hj h₁ h₂
  exact ⟨hc,by simpa using hj,h₁,h₂⟩

variable (h : Broad I m σ D) (f : Scanning I m c)
include h f

theorem Scanning.card :
    ((k₆:ℝ)^(2*d₁)) ≤ Real.exp (4*d₀*ω₅) := by
  have hh := (radius_cap (I := I) h.unit f.range).trans
    (mul_le_mul_of_nonneg_right f.net (Real.exp_pos _).le)
  refine (pow_le_pow_left₀ (by positivity) hh _).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem Scanning.loss {s : ℝ} (hj : (j:ℝ)*s ≤ e₅) :
    ((j*k₆^(2*d₁):ℕ):ℝ)*(s*Real.exp (-(γ₅*T₅/2))) ≤ Real.exp (-ω₅) := by
  rw [h.exponent,Nat.cast_mul,Nat.cast_pow,
    mul_mul_mul_comm (j:ℝ) _ s,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul hj (Scanning.card h f) (by positivity) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right f.log (zero_le_one.trans (netLog_large (I := I) h.unit))]

end AH.Census.Group.Heat.Motion
