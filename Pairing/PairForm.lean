module

public import Pairing.PairChannel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # The weighted pair form on the original electron space -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Split
open GibbsTrace Effective Tensor Copy

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  (δ : I → X) (w : Arc X I → ℝ) (a : X → ℝ)

def rate (e : X × I) := (edgeWeight w e)^2
def drift (x : X) := 2*a x - ∑ i, (2*rate w (x,i)+2*rate w (x-δ i,i))
def well (v : X → ℝ) := ∑ x, v x • pair x x
def diffusion := ∑ e : X × I, rate w e • pairEnergy e.1 (tail δ e)

omit [Fintype I] in
theorem reindex (i : I) :
    ∑ x, (2*rate w (x-δ i,i)) • pair x x =
      ∑ x, (2*rate w (x,i)) • pair (x+δ i) (x+δ i) := by
  let F (x : X) := (2*rate w (x-δ i,i)) • pair x x
  have h := (Equiv.sum_comp (Equiv.addRight (δ i)) F).symm
  simpa only [F,Equiv.coe_addRight,add_sub_cancel_right] using h

theorem well_drift :
    well (drift δ w a) = pairField a -
      ∑ e : X × I, (2*rate w e) • (pair e.1 e.1 + pair (tail δ e) (tail δ e)) := by
  rw [well,pairField,Fintype.sum_prod_type]
  simp only [drift,sub_smul,Finset.sum_smul,add_smul,smul_add,sum_add_distrib,sum_sub_distrib]
  congr 2
  rw [sum_comm,sum_comm (f := fun x i => (2 * rate w (x,i)) • pair (tail δ (x,i)) (tail δ (x,i)))]
  exact sum_congr rfl fun i _ => reindex δ w i

theorem form_eq : effective δ w a = diffusion δ w + well (drift δ w a) := by
  rw [effective,diffusion,well_drift,rebated]
  conv_rhs => rw [add_comm,show ∀ b c d : Op X, b-c+d = b-(c-d) by intros; abel,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [credit,rate]
  module

local notation "d" => Fintype.card I
structure Mild (ν : ℝ) (w : Arc X I → ℝ) (a : X → ℝ) extends Admissible w a where
  lo : ∀ e, 1 ≤ rate w e
  hi : ∀ e, rate w e ≤ 1+ν/100
  well_lo : ∀ x, 4*Fintype.card I - 2*ν ≤ 2*a x
  well_hi : ∀ x, 2*a x ≤ 4*Fintype.card I - ν/2

variable {w a} {ν : ℝ} (hw : Mild ν w a)
include hw

omit [Fintype X] [AddCommGroup X] in
theorem Mild.top (hv : ν ≤ 1) (e : X × I) : rate w e ≤ 2 :=
  (hw.hi e).trans (by linarith only [hv])

omit [Fintype X] in
theorem drift_lo (hd : Fintype.card I ≤ 3) (hv : 0 ≤ ν) (x : X) : -3*ν ≤ drift δ w a x := by
  have h := sum_le_sum (s := univ) fun i _ => add_le_add
    (mul_le_mul_of_nonneg_left (hw.hi (x,i)) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (hw.hi (x-δ i,i)) (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  have he : (d:ℝ) ≤ 3 := by exact_mod_cast hd
  rw [drift]
  linarith only [h,hw.well_lo x,mul_le_mul_of_nonneg_right he hv,hv]

omit [Fintype X] in
theorem drift_hi (x : X) : drift δ w a x ≤ -ν/2 := by
  have h := sum_le_sum (s := univ) fun i _ => add_le_add
    (mul_le_mul_of_nonneg_left (hw.lo (x,i)) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (hw.lo (x-δ i,i)) (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  rw [drift]
  linarith only [h,hw.well_hi x]

end AH.Split
