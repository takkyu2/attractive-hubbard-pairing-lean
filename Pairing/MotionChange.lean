module

public import Pairing.MotionRatio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Change of rates with only a constant loss per fixed endpoint -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)

omit [Fintype I] in
theorem ratio_half (hr : ∀ j, 1/2 ≤ r j) (hs : ∀ j, 1/2 ≤ s j) (hs' : ∀ j, s j ≤ 2)
    (j : Dir I) : 1/8 ≤ ratioRates r s j := by
  have h : 0 < s j := lt_of_lt_of_le (by norm_num) (hs j)
  rw [ratioRates,le_div_iff₀ h]
  linarith only [pow_le_pow_left₀ (by norm_num) (hr j) 2,hs' j]

theorem tariff_le (hs : ∀ j, 1/2 ≤ s j) (h : ∀ j, |r j-s j| ≤ q) :
    tariff r s ≤ 4*d₀*q^2 := by
  have he (j : Dir I) : (r j-s j)^2 / s j ≤ 2*q^2 := by
    have hp : 0 < s j := lt_of_lt_of_le (by norm_num) (hs j)
    rw [div_le_iff₀ hp]
    have ht := pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    rw [sq_abs] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left (hs j) (sq_nonneg q)]
  apply (sum_le_sum fun j _ => he j).trans_eq
  rw [sum_const,nsmul_eq_mul,card_univ,dir_card,Nat.cast_mul,Nat.cast_ofNat]
  ring

variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

def restricted (r : Dir I → ℝ) (u : B → ℝ) (P : Word B I → Prop) :=
  ∑ w, if P w then law r u w else 0

theorem restricted_nn (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b) (P : Word B I → Prop) :
    0 ≤ restricted r u P := sum_nonneg fun _ _ => by split; exact law_nn hr hu _; exact le_rfl

theorem restricted_le (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b)
    {P P' : Word B I → Prop} (h : ∀ w, P w → P' w) :
    restricted r u P ≤ restricted r u P' := by
  apply sum_le_sum
  intro w _
  by_cases hw : P w
  · simp [hw,h _ hw]
  rw [ite_eq_right hw]
  split; exact law_nn hr hu _; exact le_rfl

include g in
theorem endpoint_change (hr : ∀ j, 1/2 ≤ r j) (hs : ∀ j, 1/2 ≤ s j) (hs' : ∀ j, s j ≤ 2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hσ : 0 < σ) (hL : σ ≤ L) (ht : 2*σ^2 ≤ Θ)
    {P : Word B I → Prop} {y : X} (hy : ∀ w, P w → dest δ w = y) :
    restricted r u P ^ 2 ≤ restricted s u P *
      (Real.exp (Θ * tariff r s) * (16/σ)^Fintype.card I) := by
  have hr₀ (j) : 0 ≤ r j := (by norm_num : (0:ℝ) ≤ 1/2).trans (hr j)
  have hs₀ (j) : 0 < s j := (by norm_num : (0:ℝ) < 1/2).trans_le (hs j)
  have he := ratio_half hr hs hs'
  apply (cs_price hr₀ hs₀ hu P).trans
  apply mul_le_mul_of_nonneg_left _ (restricted_nn (fun j => (hs₀ j).le) hu P)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hd : (σ/2)^2 ≤ Θ*(1/8) := by linarith only [ht]
  have hk := upper g he (by norm_num) hu (fun b => by linarith only [hl b]) (half_pos hσ)
    ((half_le_self hσ.le).trans hL) hd y
  rw [show 8/(σ/2) = 16/σ by ring] at hk
  apply le_trans _ hk
  exact restricted_le (r := ratioRates r s) (fun j => (by norm_num : (0:ℝ) ≤ 1/8).trans
    (he j)) hu (P' := fun w => dest δ w = y) hy

end AH.Census.Group.Heat.Motion
