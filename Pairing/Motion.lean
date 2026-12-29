module

public import Pairing.SpinAlgebra
public import Pairing.Geometry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Isolating a single displacement with an occupation commutator -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Transport
open GibbsTrace

variable {X I : Type} [Fintype X] (x y z w : X)

theorem single_ad : ad (transfer x y) (f z) = if z = x then -f y else 0 := by
  have h := eq_neg_of_add_eq_zero_left (f_anti y z)
  have k := eq_sub_of_add_eq (f_car z x)
  rw [ad,transfer,mul_assoc,h,← mul_assoc (f z),k,Matrix.sub_mul,mul_neg,← mul_assoc]
  split <;> simp
  abel

theorem single_ad_t : ad (transfer x y) (f z)ᵀ = if z = y then (f x)ᵀ else 0 := by
  have he := congrArg Matrix.transpose (single_ad y x z)
  rw [Wire.ad_t,show (transfer y x)ᵀ = transfer x y by
    rw [transfer,transpose_mul,transpose_transpose]; rfl] at he
  split_ifs at he ⊢ <;> simp_all

theorem bilinear_ad :
    ad (transfer x y) (transfer z w) =
      (if z = y then transfer x w else 0) - (if w = x then transfer z y else 0) := by
  conv_lhs => rhs; rw [transfer]
  rw [ad_mul',single_ad_t,single_ad,ite_mul,mul_ite,zero_mul,mul_zero,mul_neg]
  split_ifs <;> simp [transfer,sub_eq_add_neg]

theorem occupied :
    ad (occ z) (transfer x y) =
      (if x = z then transfer x y else 0) - (if y = z then transfer x y else 0) := by
  rw [show occ z = transfer z z from (ft_f _).symm,bilinear_ad]
  split_ifs <;> simp_all

theorem conservative : ad (∑ z : X, occ z) (transfer x y) = 0 := by
  simp only [ad_sum,occupied,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sub_self]

variable [AddCommGroup X] [Fintype I] (δ : I → X)

def moves := ∑ a : Arc X I, transfer (dst δ a) (src δ a)
def motion := ad (moves δ) (transfer x y)

theorem displace : motion x y δ =
    (∑ j, transfer (near δ x j) y) - ∑ j, transfer x (near δ y j) := by
  rw [motion,moves,ad_sum]
  simp only [bilinear_ad,sum_sub_distrib]
  congr 1
  · rw [← sum_near δ (fun u v => if x = v then transfer u y else 0),
      ← sum_near_rev δ (fun u v => if x = v then transfer u y else 0)]
    simp only [← ite_sum_zero,sum_ite_eq,mem_univ,ite_true]
  rw [← sum_near δ (fun u v => if y = u then transfer x v else 0)]
  simp only [← ite_sum_zero,sum_ite_eq,mem_univ,ite_true]

theorem bounded_motion (hd : Fintype.card I ≤ 3) : Bound (motion x y δ) 12 := by
  have hh (f : Dir I → Single X) (h : ∀ j, Bound (f j) 1) : Bound (∑ j, f j) 6 := by
    apply (Bound.sum (u := fun _ => 1) (fun i _ => h i)).mono
    rw [sum_const,card_univ,nsmul_eq_mul,dir_card]
    push_cast
    linarith only [show (Fintype.card I:ℝ) ≤ 3 by exact_mod_cast hd]
  rw [displace,show (12:ℝ) = 6+6 by norm_num]
  exact (hh _ fun _ => transfer_bound ..).sub (hh _ fun _ => transfer_bound ..)

theorem isolate (hs : Simple δ) (j : Dir I)
    (hy : y ≠ near δ x j) (h : ∀ k, near δ y k ≠ near δ x j) :
    ad (occ (near δ x j)) (motion x y δ) = transfer (near δ x j) y := by
  have hi (k : Dir I) : near δ x k = near δ x j ↔ k = j := by
    simp [near,hs.inj.eq_iff]
  simp only [displace,ad_sub',Wire.ad_sum_right,occupied,hi,ite_eq_right hy,
    ite_eq_right (hs.distinct δ x j).symm,ite_eq_right (h _),sub_zero,
    sum_const_zero,sum_ite_eq',mem_univ,ite_true]

end AH.Transport
