module

public import Pairing.Cell
public import Pairing.Shell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A trial exclusion radius shorter than the healing length -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Jastrow
open Planar

def activity (ν M : ℝ) := ν * M / 100000

theorem radius_exists {ν K : ℝ} (hv : 0 < ν) (hv' : ν ≤ 1) (hk : 4 ≤ K)
    (hs : (K+1)^2 * ν ≤ 1) :
    ∃ q : ℕ, 1 ≤ q ∧ logCell K ν ≤ 8 * harmonicSum q ∧
      (2*(q:ℝ)+1)^2 * activity ν (logCell K ν) ≤ 1/2 := by
  let a := Real.sqrt (Real.sqrt (1/ν))
  let q := ⌈a⌉₊
  have h1 : 1 ≤ a := by
    unfold a
    rw [Real.one_le_sqrt,Real.one_le_sqrt,le_div_iff₀ hv]
    simpa using hv'
  have hq : a ≤ (q:ℝ) := Nat.le_ceil _
  have h2 : 1 ≤ (q:ℝ) := h1.trans hq
  have h3 : (q:ℝ) ≤ 2*a := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    unfold q
    linarith only [h,h1]
  have ha : a^4 = 1/ν := by
    rw [show 4 = (2:ℕ)*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have h4 : (q:ℝ)^4 * ν ≤ 16 := by
    have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ q) h3 4
    rw [mul_pow,ha] at h
    field_simp at h
    linarith only [h]
  have hM : logCell K ν ≤ 4 * Real.log q := by
    have he : (cell K ν:ℝ) ≤ 1/ν := by
      have hk' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) hk
      apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ K / Real.sqrt ν)).le.trans
      have h : (K+1)*Real.sqrt ν ≤ 1 := by
        apply le_of_sq_le_sq _ zero_le_one
        rwa [mul_pow,Real.sq_sqrt hv.le,one_pow]
      rw [le_div_iff₀ hv,add_mul,one_mul,← Real.sq_sqrt hv.le]
      have hz := Real.sqrt_pos.mpr hv
      have hb := Real.sqrt_le_one.mpr hv'
      rw [Real.sqrt_sq hz.le]
      field_simp
      nlinarith only [h,hb,hz]
    have hq4 := pow_le_pow_left₀ (zero_le_one.trans h1) hq 4
    rw [ha] at hq4
    have h := Real.log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ) < 4)
      (cell_four hk hv hv')) (he.trans hq4)
    rw [Real.log_pow,Nat.cast_ofNat] at h
    exact h
  have qp := zero_lt_one.trans_le h2
  refine ⟨q,by exact_mod_cast h2,?_,?_⟩
  · linarith only [hM,Real.log_le_log qp (show (q:ℝ) ≤ 1+q by linarith),harmonic_log q]
  have hu : logCell K ν ≤ 4*q := by linarith only [hM,Real.log_le_sub_one_of_pos qp]
  have hm := one_le_logCell hk hv hv'
  unfold activity
  calc
    _ ≤ (3*(q:ℝ))^2 * (ν * (4*q) / 100000) := by gcongr; linarith only [h2]
    _ ≤ 1/2 := by linarith only [h4,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (q:ℝ)^3*ν)]

end AH.Jastrow
