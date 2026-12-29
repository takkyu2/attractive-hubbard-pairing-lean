module

public import Pairing.ListStock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The pin loss and the lower tail on eligible edges in the closed sample -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

namespace Plan

variable {L : Plan u v p η J} {x : Ω → L.Out}

theorem Samples.pins (h : L.Samples μ x Z) (hz : 0 < Z) (H : ℝ) :
    μ (fun o => bit (¬L.pinned (L.index (x o)))) ≤
      μ (fun o => bit (¬L.goodPins H (L.before (x o)))) + 2*Low.price η H 0 := by
  let A := fun o => L.goodPins H (L.before o) ∧ ¬L.pinned (L.index o)
  have hg (o) : bit (¬L.pinned (L.index (x o))) ≤
      bit (¬L.goodPins H (L.before (x o))) + bit (A (x o)) := by
    by_cases hv : L.goodPins H (L.before (x o))
    · rw [bit_false (not_not.mpr hv),zero_add]
      exact bit_mono fun he => ⟨hv,he⟩
    rw [bit_true hv]
    exact (bit_le _).trans (le_add_of_nonneg_right (bit_nn _))
  refine (μ.mono hg).trans ?_
  rw [μ.add]
  refine add_le_add le_rfl (h.event hz A _ ?_)
  intro j r
  by_cases he : L.goodPins H ⟨j,r⟩
  · have hs (z) : H ≤ supply (L.G j) (L.d j) (shut (L.I j)) r (p z) :=
      le_of_not_gt fun ht => he z (mem_filter.mpr ⟨mem_univ _,ht⟩)
    refine le_trans ?_ ((L.terms j).unpinned _ _ hs)
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
      (bit_mono And.right) (mass_nn _ _ _ _ _ (L.terms j).pos ..)
  have hn (a : L.ListAt j) (b : L.I j → Bool) : ¬A ⟨j,r,a,b⟩ := fun hh => he hh.1
  simp only [fun a b => bit_false (hn a b),mul_zero,sum_const_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    (prod_nonneg fun _ _ => (L.terms j).nonneg ..)

theorem Samples.tail (h : L.Samples μ x Z) (hz : 0 < Z) (B : ℝ) (m k : ℕ) (R : Finset E) :
    μ (fun o => bit (R ⊆ starved u v (L.index (x o)).2 B m k (L.current (x o)))) ≤
      (2*Low.price η B (k+(m:ℝ)))^R.card := by
  refine h.event hz (fun o => R ⊆ starved u v (L.index o).2 B m k (L.current o)) _ ?_
  exact fun j r => (L.terms j).starving _ r B m k R

end Plan
end AH.Label
