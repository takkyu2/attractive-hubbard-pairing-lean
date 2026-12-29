module

public import Pairing.Extensive
public import Pairing.PairProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Taylor coefficients for paired input vectors -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Rotation
open GibbsTrace

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)
  (hs : Simple δ) {v : Ket X} (hv : Paired v)

local notation "S" => generator δ
local notation "K" => kinetic δ
local notation "M" => defects X

theorem defects_t (X : Type) [Fintype X] : (defects X)ᵀ = defects X := by
  simp only [defects,transpose_sum,mismatch_t]

theorem symm_ad {B : Op X} (h : Bᵀ = B) : (ad B S)ᵀ = ad B S := by
  rw [ad,transpose_sub,transpose_mul,transpose_mul,generator_t,h,neg_mul,mul_neg,neg_sub_neg]

include hs hv

theorem generator_action : S * v = K * v := by
  have h (x : X) : ad (mismatch x) (fan δ x) * v = fan δ x * v := by
    rw [ad,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,hv x,Matrix.mul_zero,sub_zero,
      hv.project_odd (fan_odd δ hs x)]
  rw [generator_fan,Matrix.smul_mul,Matrix.sum_mul]
  simp only [h,← Matrix.sum_mul,fan_total,Matrix.add_mul]
  module

theorem ad_bracket {B : Op X} (h : Bᵀ = B) :
    bracket v (ad B S) = 2 * bracket v (K * B) := by
  have he : bracket v (S*B) = -bracket v (B*S) := by
    rw [← bracket_t,transpose_mul,generator_t,h,mul_neg,bracket,Matrix.mul_neg,Matrix.neg_mul,
      trace_neg,bracket]
  have h' : bracket v (B*S) = bracket v (B*K) :=
    bracket_congr _ (by rw [Matrix.mul_assoc,generator_action δ hs hv,Matrix.mul_assoc])
  rw [ad,bracket_sub,he,h',← bracket_t _ (B*K),transpose_mul,h,(kinetic_symm δ).eq]
  ring

theorem kinetic_zero : bracket v K = 0 := by
  have e := congrArg (bracket v) (fan_total δ)
  rw [bracket_sum,bracket_add] at e
  have h (x : X) := hv.odd_zero (fan_odd δ hs x)
  simp only [h,sum_const_zero] at e
  linarith only [e]

theorem defects_first : bracket v (ad M S) = 0 := by
  rw [ad_bracket δ hs hv (defects_t _),bracket,Matrix.mul_assoc,Matrix.mul_assoc,hv.defects_zero]
  simp

theorem defects_second : bracket v (ad (ad M S) S) = 4 * bracket v (K*K) := by
  have h : ad M S * v = K*v + K*v := by
    rw [ad,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,hv.defects_zero,Matrix.mul_zero,
      sub_zero,generator_action δ hs hv,hv.two_defects δ hs]
  have e : bracket v (K * ad M S) = bracket v (K*K + K*K) :=
    bracket_congr _ (by rw [Matrix.mul_assoc,h,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc])
  rw [ad_bracket δ hs hv (symm_ad δ (defects_t _)),e,bracket_add]
  ring

end AH.Rotation
