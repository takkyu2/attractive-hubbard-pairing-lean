module

public import Pairing.Ket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Exact second-order identity on the subspace of local pairs

The mismatch projected at a site selects precisely the star of bonds
incident on it. Cross terms from different edges of this star vanish.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Paired
open GibbsTrace

variable {X I : Type} [Fintype X] {v : Ket X} (hv : Paired v)
include hv

theorem project_odd {x : X} {B : Op X} (h : OddAt x B) :
    mismatch x * (B*v) = B*v := by
  have e := congrArg (fun A : Op X => A*v) h
  simpa only [Matrix.add_mul,Matrix.mul_assoc,hv x,Matrix.mul_zero,add_zero] using e

theorem project_link (z : X) {x y : X} (h : x ≠ y) :
    mismatch z * (link x y * v) =
      (if x = z then link x y * v else 0) + (if y = z then link y x * v else 0) := by
  by_cases hx : x = z
  · subst z
    rw [hv.project_odd (odd_link h),ite_eq_left rfl,ite_eq_right h.symm,add_zero]
  by_cases hy : y = z
  · subst z
    rw [link_symm,hv.project_odd (odd_link h.symm),ite_eq_right hx,ite_eq_left rfl,zero_add]
  rw [← Matrix.mul_assoc,(even_link hx hy).eq,Matrix.mul_assoc,hv z,Matrix.mul_zero,
    ite_eq_right hx,ite_eq_right hy,add_zero]

theorem link_identity {x y : X} (h : x ≠ y) :
    bracket v (link x y * link x y) + 2 * bracket v (pairEnergy x y) =
      2 * (bracket v (siteN x) + bracket v (siteN y)) := by
  have he {z w : X} (hw : z ≠ w) : bracket v (exchange z w) = 0 := by
    apply (bracket_congr v (C := 0) ?_).trans (bracket_zero _)
    rw [← exchange_right hw,Matrix.mul_assoc,hv.singles_zero,Matrix.mul_zero,Matrix.zero_mul]
  have hc (s : Bool) : bracket v (num s x * num s y) = bracket v (countBoth x y) := by
    apply bracket_congr
    rw [countBoth,Matrix.mul_assoc,hv.num_eq_pair,(show num s x * (pair y y * v) =
      pair y y * (num s x * v) by rw [← Matrix.mul_assoc,(num_pair_comm ..).eq,Matrix.mul_assoc]),
      hv.num_eq_pair,← Matrix.mul_assoc,(pair_comm ..).eq]
  have hn (z : X) : bracket v (siteN z) = 2 * bracket v (pair z z) := by
    rw [siteN,bracket_add,bracket_congr v (hv.num_eq_pair false z),
      bracket_congr v (hv.num_eq_pair true z),two_mul]
  rw [link_sq h,pairEnergy,pairGrad_eq]
  simp only [bracket_add,bracket_sub,he h,he h.symm,hc,hn]
  ring

variable [AddCommGroup X] [Fintype I] (δ : I → X) (hs : Simple δ)
include hs

theorem star_select (z : X) : mismatch z * (kinetic δ * v) = fan δ z * v := by
  let f (x y : X) := if x = z then link x y * v else 0
  have he : ∑ x, ∑ j, f x (near δ x j) = fan δ z * v := by
    simp only [f,← ite_sum_zero, sum_ite_eq',mem_univ,ite_true,fan,Matrix.sum_mul,spokes]
  have e : mismatch z * ((∑ x, fan δ x)*v) =
      (∑ x, ∑ j, f x (near δ x j)) + ∑ x, ∑ j, f (near δ x j) x := by
    simp only [fan,spokes,Matrix.sum_mul,Matrix.mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun j _ =>
      hv.project_link z (hs.distinct δ x j).symm
  rw [sum_near_rev δ f,he,fan_total,Matrix.add_mul,Matrix.mul_add] at e
  ext a b
  have e' := congrArg (fun u : Ket X => u a b) e
  simp only [Matrix.add_apply] at e'
  linarith only [e']

theorem two_defects : defects X * (kinetic δ * v) = kinetic δ * v + kinetic δ * v := by
  rw [defects,Matrix.sum_mul]
  simp only [hv.star_select δ hs,← Matrix.sum_mul,fan_total,Matrix.add_mul]

theorem fan_square (x : X) : bracket v (fan δ x * fan δ x) =
    ∑ j, bracket v (spokes δ x j * spokes δ x j) := by
  rw [fan,Matrix.sum_mul,bracket_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum,bracket_sum]
  apply sum_eq_single_of_mem j (mem_univ _)
  intro i _ e
  have h : OddAt (near δ x j) (spokes δ x j) := by
    rw [spokes,link_symm]; exact odd_link (hs.distinct δ x j)
  apply hv.odd_zero (h.mul_right _)
  exact even_link (hs.distinct δ x j).symm ((hs.unique δ x).ne e)

theorem star_mass : ∑ x, bracket v (fan δ x * fan δ x) = 2 * bracket v (kinetic δ * kinetic δ) := by
  have h (x : X) : bracket v (fan δ x * fan δ x) = bracket v (fan δ x * kinetic δ) := by
    have e := congrArg Matrix.transpose (hv.project_odd (fan_odd δ hs x))
    rw [transpose_mul,transpose_mul,fan_t,mismatch_t] at e
    rw [bracket,bracket,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (fan δ x) v,← hv.star_select δ hs,← Matrix.mul_assoc _ (mismatch x),
      e,← Matrix.mul_assoc]
  simp only [h,← bracket_sum,← Matrix.sum_mul,fan_total,Matrix.add_mul,bracket_add,two_mul]

theorem kinetic_identity :
    bracket v (kinetic δ * kinetic δ) + 2 * bracket v (pairK δ) =
      4 * Fintype.card I * bracket v (N X) := by
  have e := sum_congr (s₁ := univ) rfl fun x _ => sum_congr (s₁ := univ) rfl fun j _ =>
    hv.link_identity (hs.distinct δ x j).symm
  have en : (∑ x, ∑ j, bracket v (siteN (near δ x j))) =
      (∑ x : X, ∑ _ : Dir I, bracket v (siteN x)) :=
    sum_near_rev δ (fun x _ => bracket v (siteN x))
  have ek := congrArg (bracket v) (pairK_twice δ)
  simp only [bracket_sum,bracket_add] at ek
  have evn : ∑ x, bracket v (siteN x) = bracket v (N X) := (bracket_sum v univ siteN).symm
  have ha := hv.star_mass δ hs
  simp only [hv.fan_square δ hs,spokes] at ha
  simp only [sum_add_distrib,← Finset.mul_sum] at e
  rw [en] at e
  simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,dir_card,Nat.cast_mul,
    Nat.cast_ofNat,evn,ek] at e
  linarith only [e,ha]

end AH.Paired
