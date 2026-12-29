module

public import Pairing.Ordering
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Hard-core identities inside the spinful Fock space -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace

variable {X : Type} [Fintype X] {x y : X}

theorem b_c_comm (x y : X) (s : Bool) : Commute (b x) (c s y) := by
  rw [Commute,SemiconjBy,b,mul_assoc,eq_neg_of_add_eq_zero_left (c_anti false s x y),
    mul_neg,← mul_assoc,eq_neg_of_add_eq_zero_left (c_anti true s x y),neg_mul,neg_neg,mul_assoc]

theorem b_ct_comm (h : x ≠ y) (s : Bool) : Commute (b x) (c s y)ᵀ := by
  have e (r : Bool) : c r x * (c s y)ᵀ = -((c s y)ᵀ * c r x) :=
    eq_neg_of_add_eq_zero_left (by rw [c_car,ite_eq_right (by simp [h])])
  rw [Commute,SemiconjBy,b,mul_assoc,e,mul_neg,← mul_assoc,e,neg_mul,neg_neg,mul_assoc]

theorem b_comm (x y : X) : Commute (b x) (b y) :=
  (b_c_comm ..).mul_right (b_c_comm ..)

theorem b_bt_comm (h : x ≠ y) : Commute (b x) (b y)ᵀ := by
  rw [show b y = c true y * c false y by rfl,transpose_mul]
  exact (b_ct_comm h _).mul_right (b_ct_comm h _)

theorem b_nil (x : X) : b x * b x = 0 := by
  conv_lhs => rhs; rw [b]
  rw [← mul_assoc,(b_c_comm ..).eq]
  unfold b
  rw [mul_assoc,mul_assoc,c_nil,mul_zero,mul_zero]

theorem b_ad (x y : X) : ad (b x)ᵀ (b y) = if x = y then siteN x - 1 else 0 := by
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl,ad,pair_empty,← pair,siteN]
    abel
  rw [ite_eq_right h,ad,(b_bt_comm (Ne.symm h)).eq,sub_self]

theorem b_pair_ad (x y z : X) :
    ad (pair x y) (b z) = if x = z then (siteN x-1) * b y else 0 := by
  have e : ad (b y) (b z) = 0 := sub_eq_zero.mpr (b_comm y z).eq
  rw [pair,ad_mul,e,b_ad,mul_zero,zero_add,ite_mul,zero_mul]

theorem ad_defects (x : X) : ad (defects X) (b x) = 0 := by
  rw [defects_eq,ad_sub,ad_add,ad_d_b,ad_n_b]
  abel

theorem reorder_siteN (x : X) : (reorder X).act (siteN x) = siteN x := by
  rw [siteN,map_add,reorder_num,reorder_num]

theorem reorder_ad (A B : Op X) : (reorder X).act (ad A B) =
    ad ((reorder X).act A) ((reorder X).act B) := by rw [ad,map_sub,map_mul,map_mul]; rfl

theorem q_pair (x y : X) : (reorder X).act (pair x y) = (q x)ᵀ * q y := by
  rw [pair,map_mul,(reorder X).transp]; rfl

theorem q_number (x : X) : (q x)ᵀ * q x = pair x x := by rw [← q_pair,reorder_pair]

theorem q_hole (x : X) : q x * (q x)ᵀ = 1 - siteN x + pair x x := by
  have e := congrArg (reorder X).act (pair_empty x)
  rw [map_mul,(reorder X).transp,map_add,map_sub,map_one,map_add,reorder_num,reorder_num,
    reorder_pair] at e
  exact e

theorem q_hop_ad (x y z : X) :
    ad ((q x)ᵀ * q y) (q z) = if x = z then (siteN x-1) * q y else 0 := by
  rw [← q_pair,q,← reorder_ad,b_pair_ad,apply_ite (reorder X).act,map_mul,map_sub,
    reorder_siteN,map_one,map_zero]; rfl

theorem q_double_ad (x : X) : ad (double X) (q x) = -q x := by
  have e := congrArg (reorder X).act (ad_d_b x)
  rw [reorder_ad,reorder_double,map_neg] at e
  exact e

theorem q_defects_ad (x : X) : ad (defects X) (q x) = 0 := by
  have e := congrArg (reorder X).act (ad_defects x)
  rw [reorder_ad,reorder_defects,map_zero] at e
  exact e

theorem q_commutator (x y : X) :
    q x * (q y)ᵀ - (q y)ᵀ * q x = if x = y then 1-siteN x else 0 := by
  have e := congrArg (reorder X).act (b_ad y x)
  rw [reorder_ad,(reorder X).transp,apply_ite (reorder X).act,map_sub,map_one,
    reorder_siteN,map_zero,ad] at e
  rw [← neg_sub]
  unfold q
  rw [e]
  by_cases h : x = y
  · subst y; simp
  simp [h,(Ne.symm h)]

end AH
