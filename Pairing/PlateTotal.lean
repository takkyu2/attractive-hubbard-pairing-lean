module

public import Pairing.PlatePart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Global comparison with a closed-only reserve event -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Plate
open Function QXY QXY.Ray QXY.Dipole Quotas

variable {n : ℕ} {a : Site n} {η H B Z D b δ ζ : ℝ}
  {J Ω : Type} [Fintype J] {μ : Mean Ω}

variable {P : Book Prod.fst tip (Park.pins a) J} {j : J} {T : Rates η D}
  {w : Stream n} {bgt : ℝ} {A : J → Prop} {idx : Ω → J} {curr : Ω → Park.Field n}

open Park

def Bounded (T : Rates η D) (P : Book Prod.fst tip (pins a) J) :=
  ∀ j, P.fee j ≠ 0 → T.small (P.N j)

def credit (T : Rates η D) (P : Book Prod.fst tip (pins a) J)
    (U : Trial w bgt) (A : J → Prop) (j : J) (t : Park.Field n) :=
  prizeAt T P U j t * bit (A j)

omit [Fintype J] in
theorem part_credit (T : Rates η D) (P : Book Prod.fst tip (pins a) J)
    (U : Trial w bgt) (A : J → Prop) (j : J) :
    P.part none j (credit T P U A j) = P.part none j (prizeAt T P U j) * bit (A j) := by
  simp only [Book.part,credit,sum_mul,mul_assoc]

theorem Bounded.pair (hs : Bounded T P) (A : J → Prop) :
    reward (lengthCost a) * P.sum none (credit T P (thin a).trial A) ≤ P.made A true + P.made A false := by
  rw [Book.sum,mul_sum,Book.made,Book.made,Book.sum,Book.sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hf : P.fee j = 0
  · simp [hf]
  rw [mul_left_comm,← mul_add,part_credit,P.part_const,P.part_const,← add_mul,← mul_assoc (reward _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (at_pair (P := P) (hs j hf)) (bit_nn _)) (P.nn j)

theorem Bounded.turn (hs : Bounded T P) (d : Bool) (v : J → ℝ) :
    reward 8 * P.sum none (prizeAt T P (around n d)) ≤
      16 * P.sum none (fun j t => (v j + crossings n t d)^2) := by
  rw [Book.sum,Book.sum,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hf : P.fee j = 0
  · simp [hf]
  rw [mul_left_comm,mul_left_comm (16:ℝ)]
  exact mul_le_mul_of_nonneg_left (at_turn (P := P) (hs j hf) d _) (P.nn j)

end AH.Plate
