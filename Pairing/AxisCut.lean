module

public import Pairing.AxisVote
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Seam orientation in both planar directions -/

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

open QXY QXY.Dipole Stack
variable {n : ℕ} {K : Type} [Fintype K]

def seam (a : Bool) (e : Bond n) : ℤ :=
  if e.2 = a ∧ (if a then e.1.2 else e.1.1) = column n then 1 else 0

theorem crossing (a : Bool) (u : Bond n → ℤ) :
    (toll (seam a) u : ℝ) = Park.crossings n u a := by
  change _ = periodSum n a (realFlow u)
  simp only [toll,Fintype.sum_prod_type,Fintype.sum_bool,periodSum,directed,flux]
  cases a
  · simp [seam,realFlow]
  simp [seam,realFlow,QXY.Dipole.flip]

theorem crossing_all (a : Bool) (t : K × Bond n → ℤ) :
    (toll (fun e => seam a e.2) t : ℝ) = ∑ k, transverse a k t := by
  rw [toll,Fintype.sum_prod_type,Int.cast_sum]
  exact sum_congr rfl fun k _ => crossing a (plane k t)

end AH.Assigned
