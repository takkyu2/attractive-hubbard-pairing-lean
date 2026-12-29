module

public import Pairing.Jastrow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A product gradient estimate on occupied sites only -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Jastrow

theorem prod_diff {Y : Type} (u v : Y → ℝ) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ 1) (D : Finset Y) :
    |(∏ i ∈ D, u i) - ∏ i ∈ D, v i| ≤ ∑ i ∈ D, |u i - v i| := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,show u i * (∏ j ∈ D, u j) -
      v i * (∏ j ∈ D, v j) = (u i - v i) * (∏ j ∈ D, u j) +
        v i * ((∏ j ∈ D, u j) - ∏ j ∈ D, v j) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (hv i), abs_of_nonneg (prod_nonneg (s := D) (fun j _ => hu j))]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _)
      (prod_le_one₀ (fun j _ => hu j) (fun j _ => hu' j)))
      ((mul_le_of_le_one_left (abs_nonneg _) (hv' i)).trans ih)

variable {X : Type} [Fintype X] {f : X → X → ℝ} (hf : Profile f)
include hf

theorem field_diff (x y : X) (a : Bits X) :
    |field f x a ^ 2 - field f y a ^ 2| ≤
      2 * ∑ z, |factor f x a z - factor f y a z| := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (field_nn hf ..) (field_nn hf ..))]
  exact mul_le_mul (by linarith only [field_le hf x a,field_le hf y a])
    (prod_diff _ _ (factor_nn hf x a) (factor_le hf x a) (factor_nn hf y a) (factor_le hf y a) _)
    (abs_nonneg _) (by norm_num)

omit hf in
theorem field_empty (x : X) (a : Bits X) {D : Finset X}
    (hd : ∀ z, z ∉ D → f x z = 1) (he : ∀ z ∈ D, a z = false) :
    field f x a = 1 := by
  apply prod_eq_one
  intro z _
  by_cases h : z ∈ D
  · simp [factor,he z h]
  simp [factor,hd z h]

end AH.Jastrow
