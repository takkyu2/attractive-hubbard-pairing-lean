module

public import Pairing.AnnularBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two-dimensional upper bound with both density factors -/

@[expose] public section
noncomputable section
namespace AH
open Planar Block

def power (t U β K ν : ℝ) := 1/(16000000000*(β*scale t U)*target K ν)

variable {n : ℕ} {t U β ν K : ℝ}
local notation "J" => scale t U
local notation "m" => chem 2 t U ν
local notation "M" => logCell K ν
local notation "ρ" => target K ν
local notation "W" => width0 K ν

theorem power_pos (h : Region t U ν β) (hk : 4 ≤ K) : 0 < power t U β K ν := by
  obtain ⟨u,hu,-,-,-,e⟩ := slope h hk
  rw [power,← e]
  positivity

theorem planar_upper (h : Region t U ν β) (hk : 4 ≤ K) (hw : Real.sqrt (1/ν) ≤ side n)
    (x y : Plane n) :
    G (square n) t U m β x y ≤
      1200000*ρ*(1+(R (y-x):ℝ))^(-power t U β K ν) := by
  obtain ⟨u,hu,hu',he,hp,eq⟩ := slope h hk
  have hm := one_le_logCell hk h.hν h.one
  have hn : 0 < ρ := mul_pos h.hν (zero_lt_one.trans_le hm)
  let r := R (y-x)
  have ht : G (square n) t U m β x y ≤
      300000*ρ*Real.exp (1+Real.log (1+(r:ℝ))*(-(u/4))) := by
    rcases le_or_gt r (4*W) with hr|hr
    · have hd := planar_density_upper n h.window hw h.two hk
      have h0 : 1 ≤ Real.exp (1+Real.log (1+(r:ℝ))*(-(u/4))) := by
        apply Real.one_le_exp_iff.mpr
        linarith only [he,mul_le_mul_of_nonneg_left (near_log h hk hr) hu.le]
      apply (G_le (square n) t U m β x y).trans
      linarith only [hd,hn,mul_le_mul_of_nonneg_left h0 hn.le]
    let d := r-2*W
    have hs : 2*W ≤ d := by unfold d; omega
    have hr' : d+2*W ≤ r := by unfold d; omega
    have hr'' : r ≤ 2*d := by unfold d; omega
    have he' := annular x y h hk hs hr' hu.le hu'
    have hq : harmonicSum (2*W) ≤ 20*M := by
      linarith only [harmonic_upper (2*W), near_log h hk (r := 2*W) (by omega)]
    apply he'.trans
    apply mul_le_mul (by linarith only [hn]) _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right hp (mul_nonneg hu.le (harmonic_nonneg d))
    linarith only [h1,he,mul_le_mul_of_nonneg_left hq hu.le,
      mul_le_mul_of_nonneg_left (far_log hr'') hu.le]
  apply ht.trans
  rw [Real.exp_add,← mul_assoc,power,← eq,Real.rpow_def_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have h4 : Real.exp 1 ≤ 4 := (Real.exp_le_exp.mpr log_four).trans_eq
    (Real.exp_log (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left h4 hn.le]

theorem planar_scaled_upper (h : Region t U ν β) (hk : 4 ≤ K)
    (hw : Real.sqrt (1/ν) ≤ side n) (x y : Plane n) :
    G (square n) t U m β x y ≤
      1200000*ρ*(1+(R (y-x):ℝ)/cell K ν)^(-power t U β K ν) := by
  have hs : 1 ≤ (cell K ν:ℝ) := by linarith only [cell_four hk h.hν h.one]
  have hn : 0 < ρ := mul_pos h.hν (zero_lt_one.trans_le (one_le_logCell hk h.hν h.one))
  apply (planar_upper h hk hw x y).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add le_rfl (div_le_self (by positivity) hs)) (neg_nonpos.mpr (power_pos h hk).le)

end AH
