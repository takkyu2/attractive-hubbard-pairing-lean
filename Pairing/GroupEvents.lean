module

public import Pairing.GroupLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Factorization by region of the penalty on a local occupation history -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records

variable {J C B : Type} [Fintype C] [Fintype J] [Fintype B] (F : J → C) (c : C)
  {n : ℕ} (S : Finset (Coord n)) (a g u : ℝ) (z : State J n)

def count (w : Fock J) := ((odd w).filter fun j => F j = c).card

def area :=
  ∑ i ∈ S, dt (side n)*a*((count F c (z (i-1)):ℝ) + count F c (z i))/8

def portion (k : Coord n → ℝ) :=
  Real.exp (area F c S a z) *
    ∏ i ∈ S, field F c (z (i-1)) (z i) g (fun _ => k i)

def combine (K : C → B → Coord n → ℝ) (ω : C → B) (i : Coord n) (c : C) := K c (ω c) i

omit [Fintype C] in
theorem area_pos {a : ℝ} (ha : 0 ≤ a) : 0 ≤ area F c S a z := by
  unfold area dt
  positivity

theorem sum_count (w : Fock J) : (∑ c, (count F c w:ℝ)) = ((odd w).card:ℝ) := by
  have he : ∀ j ∈ odd w, F j ∈ univ := fun j _ => mem_univ _
  have h := sum_fiberwise_of_maps_to he (fun _ => (1:ℝ))
  simpa [count] using h

theorem sum_area :
    ∏ c, Real.exp (area F c S a z) =
      ∏ i ∈ S, half (z (i-1)) a (dt (side n)) * half (z i) a (dt (side n)) := by
  simp only [half,← Real.exp_sum,← Real.exp_add,area]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← Finset.sum_div,← Finset.mul_sum,sum_add_distrib,sum_count,sum_count]
  ring

theorem test_splits (k : Coord n → C → ℝ) :
    test F S a g k z = ∏ c, portion F c S a g z (fun i => k i c) := by
  rw [test]
  simp only [portion,factor,prod_mul_distrib,sum_area,charge]
  rw [prod_comm (s := S)]
  congr 1

theorem split_sum (K : C → B → Coord n → ℝ) :
    ∑ ω, test F S a g (combine K ω) z = ∏ c, ∑ b, portion F c S a g z (K c b) := by
  simp_rw [test_splits]
  rw [Fintype.prod_sum]
  rfl

end AH.Census.Group
