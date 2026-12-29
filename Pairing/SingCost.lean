module

public import Pairing.Load
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The local hopping bound, keeping the factor of the density -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Swarm
open GibbsTrace Effective Block

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)
  {t U ν β : ℝ} {u : Arc X I → ℝ} {a : X → ℝ}
  (hc : Region t U ν β) (hd : Fintype.card I = 2 ∨ Fintype.card I = 3)
  (hu : Admissible u a)
local notation "T" => deformed δ t U u a
local notation "J" => scale t U
local notation "D" => load δ T β ν
local notation "d" => Fintype.card I
include hc
theorem region_sq : (t/U)^2 ≤ ν/1000000 := by
  have he : 0 ≤ t/U := div_nonneg hc.ht.le hc.hU.le
  have hh : t/U ≤ 1 := by nlinarith only [hc.small,hc.hν,hc.one]
  rw [sq]
  exact (mul_le_of_le_one_right he hh).trans (by nlinarith only [hc.small,hc.hν,hc.one])

include hd hu
theorem single_cost (x : X) (s : Bool) :
    ev T β (sing s x) ≤ 150000*(t/U)^2*D x := by
  have ht := deformed_symm δ t U u a hu.rev_eq
  have hl := hc.window.cold hd
  have hh := dominates δ β ht hc.hν x
  have h₀ := hc.hν.trans_le hh.1
  have he : ad T (lower s x) =
      (-t) • ad (walk δ u) (lower s x) - (U/2 + J*a x) • lower s x := by
    rw [deformed,ad_add,ad_sub,ad_smul,ad_smul,ad_smul,defects_eq,ad_sub,ad_add,
      lower_N,lower_double,field_lower]
    module
  rw [← lower_sq]
  apply (transition_second (W := (-t) • ad (walk δ u) (lower s x)) (b := 32*d*t*Real.sqrt (D x)) ht hl.hβ hc.hU
    (le_add_of_nonneg_right (mul_nonneg hl.Jpos.le (hu.nn _))) (lower_bound ..)
    (by rw [← rms_sq ht]
        exact pow_le_pow_left₀ (rms_nonneg ..) (error_radius δ β ht hc.hν hu.hop s x hc.ht) 2)
    he).trans
  have hb : Real.exp (-(β*U/4)) ≤ (t/U)^2*D x := by
    rw [show Real.exp (-(β*U/4)) = (Real.exp (-(β*U/8)))^2 by
      rw [sq,← Real.exp_add]; congr 1; ring]
    apply (pow_le_pow_left₀ (Real.exp_pos _).le hl.exp_small 2).trans
    have he' : 1024*(t/U)^2 ≤ D x := by
      linarith only [region_sq hc,hh.1,hc.hν]
    linarith only [mul_le_mul_of_nonneg_left he' (sq_nonneg (t/U))]
  have ha : (32*d*t*Real.sqrt (D x)/U)^2 =
      (32*d)^2 * (t/U)^2 * D x := by
    rw [div_pow,mul_pow,Real.sq_sqrt h₀.le]; ring
  rw [ha]
  have hp : 0 ≤ (t/U)^2 * D x := by positivity
  rcases hd with h|h <;> rw [h] <;> norm_num <;> linarith only [hb,hp]

theorem link_activity (hδ : Simple δ) (x : X) (j : Dir I) :
    |transferEV T β t x (near δ x j)| ≤ 5000*J*D x := by
  have ht := deformed_symm δ t U u a hu.rev_eq
  have h₀ := dominates δ β ht hc.hν x
  have hp := hc.hν.trans_le h₀.1
  have hj := (hc.window.cold hd).Jpos
  apply ((transfer_le _ _ hc.ht ..).trans
    (activity_le ht β hc.ht hc.hU (hδ.distinct δ x j).symm)).trans
  have he : U/32 * ev T β (mismatch x) ≤ 4800*J*D x := by
    rw [mismatch,ev_add]
    apply (mul_le_mul_of_nonneg_left
      (add_le_add (single_cost δ hc hd hu x false) (single_cost δ hc hd hu x true))
      (by linarith only [hc.hU] : 0 ≤ U/32)).trans
    have hm : U*(t/U)^2 = J/2 := by have := hc.hU; unfold scale; field_simp
    linarith only [congrArg (· * D x) hm,mul_pos hj hp]
  change _ + 16*J*(amount T β x + amount T β (near δ x j)) ≤ _
  linarith only [he,mul_pos hj hp,mul_le_mul_of_nonneg_left h₀.2.1 hj.le,
    mul_le_mul_of_nonneg_left (h₀.2.2 j) hj.le]

end AH.Swarm
