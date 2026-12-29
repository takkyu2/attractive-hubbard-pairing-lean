module

public import Pairing.PairAddition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A convenient explicit strong-coupling window, with no temperature floor -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH

def D (d : ℕ) := 4096 * ((d:ℝ)+1)^2

structure Cold (d : ℕ) (t U ν β : ℝ) : Prop where
  ht : 0 < t
  hU : 0 < U
  hν : 0 ≤ ν
  hν' : ν ≤ 4*d
  small : 512 * ((d:ℝ)+1) * t ≤ U
  low : 1 ≤ β * scale t U

namespace Cold
variable {d : ℕ} {t U ν β : ℝ} (h : Cold d t U ν β)
include h

theorem Jpos : 0 < scale t U := by
  have := h.ht
  have := h.hU
  unfold scale
  positivity

theorem hβ : 0 < β := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one h.low) h.Jpos.le

theorem μle : chem d t U ν ≤ -U/2 := by
  unfold chem
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.hν') h.Jpos.le) (by norm_num))

theorem t_le : t ≤ U := by
  nlinarith only [h.small,h.ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h.ht.le]

theorem cost_le : localCost d t U (chem d t U ν) β ≤ D d * scale t U := by
  have ht := h.ht
  have hU := h.hU
  have hb := h.hβ
  have hj := h.Jpos
  have he := radius_cost d ht.le hU hb
  rw [mul_div_assoc] at he
  have hm : t/U ≤ β*scale t U := ((div_le_one hU).mpr h.t_le).trans h.low
  have hw : 32*t*defectRadius d t U β ≤ (512 + 3072*(d:ℝ))*scale t U := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [he,hm]
  unfold localCost chem D
  linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) d),
    mul_nonneg h.hν hj.le, hj, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hj.le,
    mul_nonneg (sq_nonneg (d:ℝ)) hj.le]

theorem gap : 2 * (D d * scale t U) ≤ U/8 := by
  have hU := h.hU
  have ht := h.ht
  have e := pow_le_pow_left₀ (by positivity) h.small 2
  unfold D scale
  field_simp
  nlinarith only [e,sq_nonneg U]

theorem exp_small : Real.exp (-(β*U/8)) ≤ 32 * (t/U)^2 := by
  have hU := h.hU
  have hb := h.hβ
  have ht := h.ht
  have he : β*U/8 ≤ Real.exp (β*U/8) := by linarith only [Real.add_one_le_exp (β*U/8)]
  rw [Real.exp_neg,← one_div]
  apply (one_div_le_one_div_of_le (by positivity) he).trans
  have hl := h.low
  unfold scale at hl
  field_simp at hl ⊢
  linarith only [hl,hU]

end Cold

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] {t U ν β : ℝ}
variable (δ : I → X) (hδ : ∀ i, δ i ≠ 0) (h : Cold (Fintype.card I) t U ν β)

include hδ h

theorem density_floor :
    Real.exp (-(β * (2 * D (Fintype.card I) * scale t U))) / 2 ≤
      density δ t U (chem (Fintype.card I) t U ν) β := by
  apply le_trans _ (density_insertion δ hδ h.ht.le h.hU h.μle h.hβ)
  rw [mul_assoc 2]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.cost_le (by norm_num)) h.hβ.le)))
    (by norm_num)

theorem thermal_tail :
    Real.exp (-(β*U/8)) ≤ 8 * (t/U) *
      Real.sqrt (density δ t U (chem (Fintype.card I) t U ν) β) := by
  have hU := h.hU
  have ht := h.ht
  have hn := density_pos δ t U (chem (Fintype.card I) t U ν) β
  have e : Real.exp (-(β*U/8)) / 2 ≤ density δ t U (chem (Fintype.card I) t U ν) β := by
    apply le_trans _ (density_floor δ hδ h)
    rw [mul_assoc 2,mul_div_assoc]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left h.gap h.hβ.le))) (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hn.le,sq (Real.exp _)]
  have ew : Real.exp (-(β*U/8)) ≤ 2*density δ t U (chem (Fintype.card I) t U ν) β := by
    linarith only [e]
  exact (mul_le_mul h.exp_small ew (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

theorem virtual_le :
    virtualRadius (Fintype.card I) t U β (density δ t U (chem (Fintype.card I) t U ν) β) ≤
      (16 + 96 * Fintype.card I) * (t/U) *
        Real.sqrt (density δ t U (chem (Fintype.card I) t U ν) β) := by
  unfold virtualRadius
  rw [mul_div_assoc (96 * _)]
  linarith only [thermal_tail δ hδ h]

end AH
