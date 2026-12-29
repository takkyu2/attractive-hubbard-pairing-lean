module

public import Pairing.TieBin
import Mathlib.Tactic.Ring

/-! # The exact current representation on each fixed set of edge labels -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function

variable {I Y C E : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {l l' : I → C} {b : Y → C}

variable (u v : E → C) (p : Bool → C) (n : E → ℕ) (b : Y → C)
local notation "W₅" => Choices n

def base (n : E → ℕ) := univ.image (flow n)
def weight (D : C → ℝ) (t : E → ℤ) :=
  if div u v t = D then ∏ e, coeff (n e) (t e) else 0

theorem number_eq (s : Option Bool) (w : W₅) :
    number (request u v p n s w) b =
      if div u v (flow n w) = quota u p n b - change p s then copies (Task n) b else 0 := by
  have he := sum_demand u v p n b s w
  have hh : profile (request u v p n s w) = profile b ↔
      div u v (flow n w) = quota u p n b - change p s := by
    rw [← sub_eq_zero,he,sub_eq_zero,eq_comm]
  simp only [count,hh]

theorem collect (f : (E → ℤ) → ℝ) :
    (∑ w : W₅, f (flow n w)) = ∑ t ∈ base n, (∏ e, coeff (n e) (t e))*f t := by
  simp only [← multiplicity,sum_mul,ite_mul,zero_mul,one_mul]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => by
    have hm : flow n w ∈ base n := mem_image_of_mem _ (mem_univ _)
    simp [hm]

theorem law (s : Option Bool) (f : (E → ℤ) → ℝ) :
    (∑ w : W₅, ∑ r : Task n ≃ Y,
      if Good (request u v p n s w) b r then f (flow n w) else 0) =
      copies (Task n) b * ∑ t ∈ base n,
        weight u v n (quota u p n b - change p s) t * f t := by
  have he (w : W₅) : (∑ r : Task n ≃ Y,
      if Good (request u v p n s w) b r then f (flow n w) else 0) =
      number (request u v p n s w) b * f (flow n w) := by
    simp only [number,sum_mul,ite_mul,one_mul,zero_mul]
    congr 2
    exact Subsingleton.elim ..
  simp only [he,number_eq]
  rw [collect n (fun t =>
    (if div u v t = quota u p n b - change p s then copies (Task n) b else 0) * f t),mul_sum]
  apply sum_congr rfl
  intro t _
  unfold weight
  split <;> ring

end AH.Tie
