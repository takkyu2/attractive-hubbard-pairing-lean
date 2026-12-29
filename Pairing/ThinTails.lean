module

public import Pairing.ThinMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint lower and upper tails for arrival and departure tests -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Thinning
open Function QXY.Ray Veil

variable {I C Ω J : Type} [Fintype I] {μ : Mean Ω} {p q a b M H T D κ : ℝ}
  {r N : ℕ} {d : C → C → ℕ} {S : Finset J}
variable (hp : Allowed p)
local notation "L₀" => law I hp

def shortage (p a H : ℝ) (U : Finset I) (x : I → Bool) :=
  2*(H+a) ≤ p*U.card ∧ count U x < H

def overflow (p a : ℝ) (N : ℕ) (U : Finset I) (x : I → Bool) :=
  p*U.card + a ≤ (N:ℝ)/2 ∧ (N:ℝ) < count U x

variable {U : J → Finset I}

theorem few (hs : Set.PairwiseDisjoint (S : Set J) U) (a H : ℝ) :
    L₀ (fun x => bit (∀ j ∈ S, shortage p a H (U j) x)) ≤ (Real.exp (-a))^S.card := by
  by_cases h : ∀ j ∈ S, 2*(H+a) ≤ p*(U j).card
  · refine charge hp hs (fun j => shortage p a H (U j)) (a := -1) (b := -p/2) (c := H) ?_ ?_ ?_
    · intro j hj x hx
      linarith only [hx.2]
    · have ht : Real.exp (-1) ≤ 1/2 := by
        rw [Real.exp_neg,inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
      linarith only [mul_le_mul_of_nonneg_left ht hp.1,Real.add_one_le_exp (-p/2)]
    intro j hj
    rw [Real.exp_le_exp]
    linarith only [h j hj]
  have he (x : I → Bool) : ¬∀ j ∈ S, shortage p a H (U j) x :=
    fun hx => h fun j hj => (hx j hj).1
  simp only [fun x => bit_false (he x),Mean.const]
  positivity

theorem many (hs : Set.PairwiseDisjoint (S : Set J) U) (a : ℝ) (N : ℕ) :
    L₀ (fun x => bit (∀ j ∈ S, overflow p a N (U j) x)) ≤ (Real.exp (-a))^S.card := by
  by_cases h : ∀ j ∈ S, p*(U j).card + a ≤ (N:ℝ)/2
  · refine charge hp hs (fun j => overflow p a N (U j)) (a := 1/2) (b := p)
      (c := -(N:ℝ)/2) ?_ ?_ ?_
    · intro j hj x hx
      linarith only [hx.2]
    · have ht : Real.exp (1/2) ≤ 2 := by
        have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1/2)))
          (Real.exp_pos (1/2)).le
        rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hm
        linarith only [hm]
      linarith only [mul_le_mul_of_nonneg_left ht hp.1,Real.add_one_le_exp p]
    intro j hj
    rw [Real.exp_le_exp]
    linarith only [h j hj]
  have he (x : I → Bool) : ¬∀ j ∈ S, overflow p a N (U j) x :=
    fun hx => h fun j hj => (hx j hj).1
  simp only [fun x => bit_false (he x),Mean.const]
  positivity

end AH.Thinning
