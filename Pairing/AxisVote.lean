module

public import Pairing.StackPlan
public import Pairing.MotionLift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integer seam counts from the actual votes -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Assigned
open Function QXY.Ray Label

variable {I Y E C : Type} [Fintype I] [Fintype E] [Fintype Y]
  {u v : E → C} {p : Bool → C} {d : Y → C} {a : I → Tag Y E C}
  {r r' : I ≃ Y} {b b' : I → Bool} {N : ℕ}
  {f : Y → ℤ} {s : E → ℤ} {g : C → ℤ} {l : Tag Y E C}
  {y y' : Y} {z z' : Bool}

def addend (s : E → ℤ) (o : Option E) (z : Bool) :=
  if z then o.elim 0 s else 0

def toll (s : E → ℤ) (t : E → ℤ) := ∑ e, t e * s e

omit [Fintype I] [Fintype E] [Fintype Y] in
theorem tally_total {n : ℕ} (e : E) (s : E → ℤ) (w : Fin n → Bool) :
    (∑ j, addend s (some e) (w j)) = Tie.tally w * s e := by
  simp only [addend,Option.elim_some,← sum_filter,sum_const,nsmul_eq_mul,Tie.tally]

omit [Fintype Y] in
theorem count (s : E → ℤ) (a : I → Tag Y E C) (b : I → Bool) :
    (∑ i, addend s (group a i) (b i)) = toll s (flow a b) := by
  rw [group_sum (group a)]
  have hh (i : Fiber (group a) none) : addend s (group a i.val) (b i.val) = 0 := by
    rw [i.property]; simp [addend]
  simp only [hh,sum_const_zero,zero_add,toll]
  refine sum_congr rfl fun e _ => ?_
  refine Eq.trans ?_ (tally_total e s (vote (group a) b e))
  refine sum_congr rfl fun j _ => ?_
  rw [(row (group a) e j).property]
  rfl

def small (N : ℕ) (x : ℤ) := 8 * |x| ≤ (N:ℤ)

structure Chart (u v : E → C) (d : Y → C) (N : ℕ) (f : Y → ℤ)
    (g : C → ℤ) (s : E → ℤ) : Prop where
  close : ∀ y, small N (f y - g (d y))
  span : ∀ e, small N (g (v e) - g (u e) + N * s e)

end AH.Assigned
