module

public import Pairing.LabelDeal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One normalization for the three sectors and arbitrary current observables -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray

variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

variable {a : I → Tag Y E C} {b : I → Bool} {w : I → Option Bool}
  {s : Option Bool} {i : I} {z : Bool}

variable {P : I → Tag Y E C → ℝ}

variable (u v : E → C) (p : Bool → C) (d : Y → C) (P : I → Tag Y E C → ℝ)

omit [Fintype I] [Fintype Y] [Fintype E] [Fintype C] in
theorem stake_nn (hp : ∀ i l, 0 ≤ P i l) (i : I) (y : Y) (k : Option Bool)
    (l : Tag Y E C) (b : Bool) : 0 ≤ stake u v p d P i y k l b :=
  mul_nonneg (hp ..) (bit_nn _)

omit [Fintype Y] [Fintype E] [Fintype C] in
theorem mass_nn (hp : ∀ i l, 0 ≤ P i l) (w : I → Option Bool) (r : I ≃ Y)
    (a : I → Tag Y E C) (b : I → Bool) : 0 ≤ mass u v p d P w r a b :=
  prod_nonneg fun _ _ => stake_nn u v p d P hp ..

omit [Fintype C] [Fintype E] in
theorem fee_nn (hp : ∀ i l, 0 ≤ P i l) (a : I → Tag Y E C) : 0 ≤ fee u v p d P a :=
  mul_nonneg (mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => hp ..) (bit_nn _))
    (copies_nn ..)) (by positivity)

theorem law (h : Opened a w s) (f : (E → ℤ) → ℝ) :
    (∑ b : I → Bool, ∑ r : I ≃ Y, mass u v p d P w r a b * f (flow a b)) =
      fee u v p d P a * ∑ t ∈ Route.sector u v (volume a)
        (demand u v p d a - Tie.change p s), Route.amount (volume a) t * f t := by
  let D := demand u v p d a - Tie.change p s
  let g := fun t => bit (Tie.div u v t = D) * f t
  have he (b : I → Bool) :
      ∑ r : I ≃ Y, mass u v p d P w r a b * f (flow a b) =
        fixedFee u v p d P a * g (current (group a) b) := by
    rw [← sum_mul,matching u v p d P h,mul_assoc]; rfl
  simp only [he,← mul_sum]
  rw [sum_votes,fee,mul_assoc]
  congr 2
  rw [Route.sector,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  unfold g D bit
  split_ifs <;> simp [volume]

end AH.Label
