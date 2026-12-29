module

public import Pairing.DefectCost
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First order correction of a parity-preserving probe on one bond -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Rotation

variable {X : Type} [Fintype X] {x y : X} {A B C : Op X}

def aux (x y : X) (A : Op X) := ad (mismatch x) (ad (link x y) A)
def rest (x y : X) (A : Op X) :=
  let C := ad (link x y) A
  mismatch x * C * mismatch y + mismatch y * C * mismatch x

theorem ad_left {z : X} (ho : OddAt z B) : ad (mismatch z) B = mismatch z * B + mismatch z * B - B := by
  rw [ad,show B * mismatch z = B - mismatch z * B from eq_sub_of_add_eq' ho]; abel

theorem ad_right {z : X} (ho : OddAt z B) : ad (mismatch z) B = B - (B * mismatch z + B * mismatch z) := by
  rw [ad,show mismatch z * B = B - B * mismatch z from eq_sub_of_add_eq ho]; abel

theorem aux_odd {z : X} (h : OddAt z (link x y)) (hp : Preserves A) : OddAt z (aux x y A) :=
  let o := h.commutator (hp z)
  (o.mul_left (mm_comm ..)).sub (o.mul_right (mm_comm ..))

theorem even_aux {z : X} (hx : x ≠ z) (hy : y ≠ z) (hp : Preserves A) :
    Commute (mismatch z) (aux x y A) := by
  have h := even_link hx hy
  have hc := (h.mul_right (hp z)).sub_right ((hp z).mul_right h)
  exact ((mm_comm ..).mul_right hc).sub_right (hc.mul_right (mm_comm ..))

theorem odd_both (h : x ≠ y) : OddAt y (link x y) := by
  rw [link_symm]; exact odd_link h.symm

theorem aux_defects (hxy : x ≠ y) (hp : Preserves A) :
    ad (defects X) (aux x y A) =
      (2:ℝ) • (ad (link x y) A - rest x y A) := by
  let F := fun z => ad (mismatch z) (aux x y A)
  have he : ad (defects X) (aux x y A) = F x + F y := by
    rw [defects,ad_sum]
    have hu : ({x,y}:Finset X) ⊆ univ := subset_univ _
    rw [← sum_subset hu]
    · rw [sum_pair hxy]
    intro z _ hz
    simp only [mem_insert,mem_singleton,not_or] at hz
    exact sub_eq_zero.mpr (even_aux (Ne.symm hz.1) (Ne.symm hz.2) hp).eq
  let C := ad (link x y) A
  have hx : OddAt x C := (odd_link hxy).commutator (hp x)
  have hy : OddAt y C := (odd_both hxy).commutator (hp y)
  have hxx : F x = C := by
    change ad (mismatch x) (ad (mismatch x) C) = C
    rw [ad_right hx,ad,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
      mul_assoc C,mismatch_sq,← mul_assoc,show mismatch x*C = C - C*mismatch x
        from eq_sub_of_add_eq hx,Matrix.sub_mul,mul_assoc C,mismatch_sq]
    abel
  have hyy : F y = C - (2:ℝ) • rest x y A := by
    change ad (mismatch y) (ad (mismatch x) C) = C - (2:ℝ) •
      (mismatch x*C*mismatch y + mismatch y*C*mismatch x)
    rw [ad_right hx, ad, Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
      ← mul_assoc, show mismatch x*C = C - C*mismatch x from eq_sub_of_add_eq hx,
      Matrix.sub_mul, show mismatch y*C = C - C*mismatch y from eq_sub_of_add_eq hy,
      Matrix.sub_mul,mul_assoc C,mul_assoc C,(mm_comm x y).eq]
    module
  rw [he,hxx,hyy]
  unfold C
  module

theorem aux_diagonal (hxy : x ≠ y) (hp : Preserves A) :
    ad (link x y) (aux x y A) - ad (link x y * link x y) A =
    (-2:ℝ) • (link x y * ad (link x y) A * mismatch x +
      mismatch x * (ad (link x y) A * link x y)) := by
  have h := (odd_link hxy).commutator (hp x)
  rw [aux,ad_mul,ad,ad_right h]
  conv_lhs =>
    lhs; rhs; lhs; rw [← ad_right h,ad_left h]
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,← mul_assoc,mul_assoc (mismatch x)]
  module

theorem aux_away {S : Finset X} (ha : Away S A) :
    Away (insert x (insert y S)) (aux x y A) := by
  have inc : S ⊆ insert x (insert y S) := (subset_insert ..).trans (subset_insert ..)
  exact (away_mismatch (by simp)).ad
    ((away_link (by simp) (by simp)).ad (ha.mono inc))

theorem aux_bound {s : ℝ} (ha : Bound A s) (hs : 0 ≤ s) (x y : X) :
    Bound (aux x y A) (32*s) :=
  (bnd_ad (mismatch_bound _) (bnd_ad (link_bound ..) ha (by norm_num) hs)
    (by norm_num) (by positivity)).mono (by linarith only)

end AH.Effective
