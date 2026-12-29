module

public import Pairing.HopExpansion
public import Pairing.Prune
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Dilate the charged columns before estimating the determinant -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {α : Type} [Fintype α] [DecidableEq α]

def factor (X : Finset α) (r : ℝ) (i : α) := if i ∈ X then r else 1

def mass (X Y : Finset α) (r : ℝ) (w : α → ℝ) (j : α) :=
  |w j| * factor (X ∩ Y) r j

variable (X Y S : Finset α) (K : SqR α) (w : α → ℝ) (r p : ℝ)

omit [Fintype α] in
theorem factor_ge (hr : 1 ≤ r) (j : α) : 1 ≤ factor X r j := by
  unfold factor
  split <;> simp [hr]

omit [Fintype α] in
theorem mass_ge (hr : 1 ≤ r) (j : α) : |w j| ≤ mass X Y r w j :=
  le_mul_of_one_le_right (abs_nonneg _) (factor_ge (X ∩ Y) r hr j)

theorem scaled_entry (hr : 1 ≤ r)
    (hk : ∀ i j, |K i j| ≤ if i ∈ X ∧ j ∈ Y then r^2 else 1)
    (i j : α) :
    |(K * diagonal w) i j| * factor X r j ≤
      r * factor X r i * mass X Y r w j := by
  rw [Matrix.mul_diagonal,abs_mul]
  have hh := hk i j
  have h₀ := zero_lt_one.trans_le hr
  have h₁ := zero_le_one.trans (factor_ge X r hr i)
  by_cases h : i ∈ X ∧ j ∈ Y
  · obtain ⟨hi,hj⟩ := h
    rw [ite_eq_left (And.intro hi hj)] at hh
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
      (zero_le_one.trans (factor_ge X r hr j))).trans_eq ?_
    simp only [mass,factor,mem_inter,hj,and_true,hi,ite_true]
    ring
  rw [ite_eq_right h] at hh
  have hs : factor X r j ≤ r := by unfold factor; split <;> simp [hr]
  calc
    _ ≤ 1 * |w j| * r := mul_le_mul
      (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) hs
      (zero_le_one.trans (factor_ge X r hr j)) (by positivity)
    _ = r * |w j| := by ring
    _ ≤ _ := mul_le_mul (le_mul_of_one_le_right h₀.le (factor_ge X r hr i))
      (mass_ge X Y w r hr j) (abs_nonneg _) (mul_nonneg h₀.le h₁)

def reachable (K : SqR α) (i : α) := univ.filter fun j => K i j ≠ 0

theorem scaled_rows (hr : 1 ≤ r) (hp : 0 ≤ p) (hm : 2 * (r*p) ≤ 1)
    (hk : ∀ i j, |K i j| ≤ if i ∈ X ∧ j ∈ Y then r^2 else 1)
    (ht : ∀ i, ∑ j ∈ reachable K i, mass X Y r w j ≤ p) :
    Rows ((K * diagonal w).map abs) (factor X r)
      (fun j => r * mass X Y r w j / factor X r j) (r*p) := by
  have h₀ := zero_lt_one.trans_le hr
  have hf (j) := zero_lt_one.trans_le (factor_ge X r hr j)
  have hn (j) := (abs_nonneg _).trans (mass_ge X Y w r hr j)
  refine ⟨fun _ _ => abs_nonneg _,hf,fun j => div_nonneg (mul_nonneg h₀.le (hn j)) (hf j).le,
    mul_nonneg h₀.le hp,hm,?_,?_⟩
  · intro i
    have he : ∑ j, |(K * diagonal w) i j| * factor X r j =
        ∑ j ∈ reachable K i, |(K * diagonal w) i j| * factor X r j := by
      symm
      refine sum_subset (subset_univ _) fun j _ hj => ?_
      have hz : K i j = 0 := by simpa [reachable] using hj
      rw [Matrix.mul_diagonal,hz,zero_mul,abs_zero,zero_mul]
    simp only [Matrix.map_apply]
    rw [he]
    refine (sum_le_sum (fun j _ => scaled_entry X Y K w r hr hk i j)).trans ?_
    rw [← Finset.mul_sum,mul_right_comm r p]
    exact mul_le_mul_of_nonneg_left (ht i) (mul_nonneg h₀.le (hf i).le)
  intro i j
  rw [Matrix.map_apply,← mul_div_assoc,le_div_iff₀ (hf j),← mul_assoc,mul_comm (factor X r i)]
  exact scaled_entry X Y K w r hr hk i j

end AH.Wick.Clock
