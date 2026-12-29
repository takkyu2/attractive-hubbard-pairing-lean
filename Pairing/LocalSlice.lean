module

public import Pairing.Prepay
public import Pairing.GridSlope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Fix the two occupations only on a chosen set of sites -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open GibbsTrace Wire

variable {X I J : Type} [Fintype X] [Fintype J] (e : J ↪ X) (z : Fock J)

def restrict (a : Fock X) : Fock J := (a.1 ∘ e,a.2 ∘ e)

def select : Op X := diagonal (fun a => if restrict e a = z then 1 else 0)

def odd := univ.filter fun j => z.1 j ≠ z.2 j
def even := univ.filter fun j => z.1 j = z.2 j

def singles : Sites X := (odd z).image fun j => (e j,z.2 j)

omit [Fintype X] in
theorem singles_card : (singles e z).card = (odd z).card :=
  card_image_of_injective _ (fun _ _ h => e.injective (congrArg Prod.fst h))

theorem split_card : (even z).card + (odd z).card = Fintype.card J := by
  have h : Disjoint (even z) (odd z) := Finset.disjoint_left.mpr (fun _ he ho =>
    (mem_filter.mp ho).2 (mem_filter.mp he).2)
  rw [← card_union_of_disjoint h,show even z ∪ odd z = univ by
    ext i
    simp [even,odd,Classical.em],card_univ]

theorem select_symm : (select e z).IsSymm := diagonal_transpose _

theorem select_sq : select e z * select e z = select e z := by
  rw [select,diagonal_mul_diagonal]
  congr 1
  funext a
  split <;> simp

theorem select_bound : Bound (select e z) 1 := by
  constructor <;> intro a <;> simp [select,diagonal_apply,apply_ite abs]
  all_goals split <;> simp

theorem single_inclusion {a : Fock X} (ha : restrict e a = z) : fixedSpin (singles e z) a := by
  subst z
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  have h : a.1 (e j) ≠ a.2 (e j) := (mem_filter.mp hj).2
  rw [spin_at]
  simp only [restrict,Function.comp_apply,sign]
  have aux (u v : Bool) (hne : u ≠ v) :
      ((if u then (1:ℝ) else 0) - (if v then 1 else 0)) = if v then -1 else 1 := by
    cases u <;> cases v <;> simp_all only [Bool.false_eq_true,ite_true,ite_false,ne_eq,not_true_eq_false]
    all_goals norm_num
  exact aux _ _ h

theorem finer : mask (singles e z) * select e z = select e z := by
  rw [mask,select,diagonal_mul_diagonal]
  congr 1
  funext a
  by_cases h : restrict e a = z
  · simp [single_inclusion e z h,h]
  simp [h]

variable [AddCommGroup X] [Fintype I] {δ : I → X} (hs : Simple δ)
  (t : ℝ) {U μ β : ℝ}

include hs in
theorem shifted_slice (hμ : μ ≤ -U/2) (hβ : 0 < β) :
    subZ (H δ t U μ) (select e z) β ≤
      Real.exp (-(β*U/2)*(odd z).card) * Z δ t U μ β := by
  have hm := subZ_compare (H_symm δ t U μ) (select_symm e z) (mask_symm (singles e z))
    (select_sq e z) (mask_sq _) (L := 1) (μ := 0) (by simp) (by simp [finer])
    (by simp [ad]) β
  simp only [mul_zero,Real.exp_zero,one_mul] at hm
  refine (hm.trans (subZ_bound hs t U μ β (singles e z))).trans ?_
  rw [singles_card]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Z_pos ..).le
  exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hμ hβ.le])
    (Nat.cast_nonneg _)

end AH.Census
