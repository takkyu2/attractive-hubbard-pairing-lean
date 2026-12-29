module

public import Pairing.AxisReach
public import Pairing.AxisCut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All real endpoints contribute the same offset under every admissible bijection -/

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

structure Actual (u v : E → C) (p : Bool → C) (d : Y → C) (N : ℕ)
    (x : I → ℤ) (f : Y → ℤ) (a : I → Tag Y E C) (r : I ≃ Y)
    (b : I → Bool) (D : I → ℤ) : Prop where
  assigned : fits u v p d a (shut I) b r
  distance : ∀ i, From N (x i) (f (r i)) (D i)

variable {x D D' : I → ℤ}

theorem compare_sum (h : Chart u v d N f g s) (hn : 0 < N)
    (ha : Actual u v p d N x f a r b D) (hb : Actual u v p d N x f a r' b' D') :
    (∑ i, D i) - N * toll s (flow a b) = (∑ i, D' i) - N * toll s (flow a b') := by
  have hh (i) : D i - f (r i) - N * addend s (group a i) (b i) =
      D' i - f (r' i) - N * addend s (group a i) (b' i) :=
    h.compare (l := a i) (p := p) (z := b i) (z' := b' i) hn
      (ha.assigned i) (hb.assigned i) (ha.distance i) (hb.distance i)
  have he := congrArg (fun m : I → ℤ => ∑ i, m i) (funext hh)
  simp only [sum_sub_distrib,← mul_sum,Equiv.sum_comp,count] at he
  linarith only [he]

theorem compare_winding (h : Chart u v d N f g s) (hn : 0 < N)
    (ha : Actual u v p d N x f a r b D) (hb : Actual u v p d N x f a r' b' D') :
    (∑ i, D i : ℤ) / (N:ℝ) - (toll s (flow a b):ℝ) =
      (∑ i, D' i : ℤ) / (N:ℝ) - (toll s (flow a b'):ℝ) := by
  have he := congrArg (Int.cast (R := ℝ)) (compare_sum h hn ha hb)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at he
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  field_simp
  linarith only [he]

end AH.Assigned
