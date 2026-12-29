module

public import Pairing.LowPins
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sector masses summed over any finite set of external indices -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Quotas
open Function QXY.Ray


variable {C E J Ω : Type} [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {j : J} {s : Option Bool} {Z : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → E → ℤ}

structure Book (u v : E → C) (p : Bool → C) (J : Type) where
  N : J → E → ℕ
  D : J → C → ℝ
  fee : J → ℝ
  nn : ∀ j, 0 ≤ fee j

namespace Book
variable (P : Book u v p J)

def due (s : Option Bool) (j : J) := P.D j - Tie.change p s
def part (s : Option Bool) (j : J) (F : (E → ℤ) → ℝ) :=
  ∑ t ∈ Route.sector u v (P.N j) (P.due s j), Route.amount (P.N j) t * F t
def size (s : Option Bool) (j : J) := P.part s j (fun _ => 1)
def sum (s : Option Bool) (F : J → (E → ℤ) → ℝ) := ∑ j, P.fee j * P.part s j (F j)
def total := P.sum none (fun _ _ => 1)
def made (A : J → Prop) (z : Bool) := P.sum (some z) (fun j _ => bit (A j))

omit [Fintype E] [Fintype J] in
theorem due_base (j : J) : P.due none j = P.D j := by rw [due,Tie.stay,sub_zero]

omit [Fintype J] in
theorem part_nn {F : (E → ℤ) → ℝ} (h : ∀ t, 0 ≤ F t) : 0 ≤ P.part s j F :=
  sum_nonneg fun _ _ => mul_nonneg (Route.amount_nn ..) (h _)

omit [Fintype J] in
theorem size_nn (s : Option Bool) (j : J) : 0 ≤ P.size s j :=
  P.part_nn (fun _ => zero_le_one)

omit [Fintype J] in
theorem part_const (s : Option Bool) (j : J) (a : ℝ) :
    P.part s j (fun _ => a) = P.size s j * a := by
  simp only [part,size,mul_one,sum_mul]

theorem sum_nn {F : J → (E → ℤ) → ℝ} (h : ∀ j t, 0 ≤ F j t) : 0 ≤ P.sum s F :=
  sum_nonneg fun j _ => mul_nonneg (P.nn _) (P.part_nn (h j))

theorem made_nn (A : J → Prop) (z : Bool) : 0 ≤ P.made A z :=
  P.sum_nn fun _ _ => bit_nn _

theorem sum_const (s : Option Bool) (f : J → ℝ) :
    P.sum s (fun j _ => f j) = ∑ j, P.fee j * P.size s j * f j := by
  simp only [sum,part_const,mul_assoc]

def Observed (μ : Mean Ω) (idx : Ω → J) (curr : Ω → E → ℤ) (Z : ℝ) :=
  ∀ f, Z * μ (fun o => f (idx o) (curr o)) = P.sum none f

end Book
end AH.Quotas
