module

public import Pairing.LabelNeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent row weights and the exact multiplicity for each list of placements -/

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

def stake (u v : E → C) (p : Bool → C) (d : Y → C) (P : I → Tag Y E C → ℝ)
    (i : I) (y : Y) (k : Option Bool) (l : Tag Y E C) (b : Bool) :=
  P i l * bit (allowed l k ∧ accepts d y (ask u v p k b l))

def mass (u v : E → C) (p : Bool → C) (d : Y → C) (P : I → Tag Y E C → ℝ)
    (w : I → Option Bool) (r : I ≃ Y) (a : I → Tag Y E C) (b : I → Bool) :=
  ∏ i, stake u v p d P i (r i) (w i) (a i) (b i)

def fixedFee (u v : E → C) (p : Bool → C) (d : Y → C) (P : I → Tag Y E C → ℝ)
    (a : I → Tag Y E C) :=
  (∏ i, P i (a i)) * bit (privateOK u v p d a) * copies a d

def fee (u v : E → C) (p : Bool → C) (d : Y → C) (P : I → Tag Y E C → ℝ)
    (a : I → Tag Y E C) := fixedFee u v p d P a * 2^idle (group a)

variable (u v : E → C) (p : Bool → C) (d : Y → C) (P : I → Tag Y E C → ℝ)

omit [Fintype Y] [Fintype E] [Fintype C] in
theorem deal (h : Opened a w s) (r : I ≃ Y) (b : I → Bool) :
    mass u v p d P w r a b = (∏ i, P i (a i)) * bit (fits u v p d a w b r) := by
  unfold mass stake
  rw [prod_mul_distrib]
  congr 1
  by_cases he : fits u v p d a w b r
  · rw [bit_true he]
    exact prod_eq_one fun i _ => bit_true ⟨h.permits i,he i⟩
  rw [bit_false he]
  unfold fits at he
  obtain ⟨i,hi⟩ := not_forall.mp he
  exact prod_eq_zero (mem_univ i) (bit_false (fun hh => hi hh.2))

theorem matching (h : Opened a w s) (b : I → Bool) :
    ∑ r : I ≃ Y, mass u v p d P w r a b =
      fixedFee u v p d P a * bit (Tie.div u v (flow a b) = demand u v p d a - Tie.change p s) := by
  have he : ∑ r : I ≃ Y, bit (fits u v p d a w b r) =
      Tie.number (receipt u v p a w b) (sticky a d) := by
    unfold Tie.number
    exact sum_congr rfl fun r _ => by rw [match_iff]; unfold bit; split_ifs <;> simp_all
  simp only [deal u v p d P h,← mul_sum,he]
  by_cases ha : privateOK u v p d a <;>
    by_cases hd : Tie.div u v (flow a b) = demand u v p d a - Tie.change p s <;>
    simp [Tie.count,ledger u v p d h,ha,hd,fixedFee,copies,bit]

end AH.Label
