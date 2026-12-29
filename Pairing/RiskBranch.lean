module

public import Pairing.RiskWalk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A branch can be stopped at one flag when a descendant is unprotected -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {D : MapData n Ω} {o : Ω} {W : Mean (Sample n Ω)}

def branch (D : MapData n Ω) (j : ℕ) (p : Sample n Ω) (x : Site n) :=
  rare * alive D p (j,x) +
    (∑ y ∈ ringSites j x, alive D p (lag j,x) * alive D p (lag j,y)) +
    (rare+(ringSites j x).card) * bit (D.alarm p.1 (j+1,x))

theorem alive_nn (D : MapData n Ω) (p : Sample n Ω) (a : Request n) : 0 ≤ alive D p a :=
  mul_nonneg (bit_nn _) (bit_nn _)

theorem cap_off (H : History n) (j : ℕ) (x : Site n) :
    offspring j H x ≤ rare + (ringSites j x).card := by
  have ht : ∑ y ∈ ringSites j x, seen H (lag j,x) * seen H (lag j,y) ≤
      ∑ _y ∈ ringSites j x, (1:ℝ) :=
    sum_le_sum fun _ _ => (mul_le_of_le_one_left (bit_nn _) (bit_le _)).trans (bit_le _)
  rw [sum_const,nsmul_eq_mul,mul_one] at ht
  exact add_le_add (mul_le_of_le_one_right rare_pos.le (bit_le _)) ht

theorem branch_le (hs : Scheme μ D) (p : Sample n Ω) (j : ℕ) (x : Site n) :
    bit (D.clear p.1 (j+1,x))*ticket j p.2 (j+1,x) ≤ branch D j p x := by
  rw [ticket,ite_eq_left rfl,branch]
  have h₁ := mul_nonneg rare_pos.le (alive_nn D p (j,x))
  have h₂ := sum_nonneg (s := ringSites j x)
    (fun y _ => mul_nonneg (alive_nn D p (lag j,x)) (alive_nn D p (lag j,y)))
  by_cases ha : D.alarm p.1 (j+1,x)
  · rw [bit_true ha,mul_one]
    exact (mul_le_of_le_one_left (off_nn ..) (bit_le _)).trans
      ((cap_off ..).trans (le_add_of_nonneg_left (add_nonneg h₁ h₂)))
  rw [bit_false ha,mul_zero,add_zero]
  by_cases he : D.clear p.1 (j+1,x)
  · rw [bit_true he,one_mul,offspring]
    apply le_of_eq
    refine congrArg₂ (·+·) ?_ (sum_congr rfl fun y hy => ?_)
    · rw [alive,bit_true (hs.prev _ _ _ he ha),one_mul]
    obtain ⟨h₁',h₂'⟩ := hs.both _ _ _ _ hy he ha
    rw [alive,alive,bit_true h₁',bit_true h₂',one_mul,one_mul]
  rw [bit_false he,zero_mul]
  exact add_nonneg h₁ h₂

end AH.Risk
