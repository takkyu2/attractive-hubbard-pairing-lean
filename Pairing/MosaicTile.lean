module

public import Pairing.MosaicVertex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A fixed number of translated counting boxes suffices at the wide seam -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Spectral Census.Group.Heat.Motion Sweep.Panel
namespace Atlas
variable {C : Type} {d : C → C → ℕ} (A : Atlas I C n d)
    (g : Grid δ L) (o : X) {x y : X} {r : ℕ} {R : ℝ}
omit [Fintype I] [Fintype X]

def splitPoint (g : Grid δ L) (w : ℕ) (a : X) (b : I → Bool) :=
  a + g.lay (fun i => if b i then (w : ZMod L) else 0)

theorem splitShift (a : X) (b : I → Bool) :
    inBox g w (splitPoint g w a b - a) := by
  refine ⟨fun i => if b i then ↑w else 0,?_,fun i => ?_⟩
  · rw [splitPoint,add_sub_cancel_left,Census.Group.Heat.Motion.project]
    congr 1
    funext i
    split <;> simp
  by_cases hi : b i <;> simp [hi]

theorem splitBox [NeZero w] (hx : x ∈ Set.range (Cell.box g (2*w) y)) :
    ∃ b, x ∈ Set.range (Cell.box g w (splitPoint g w y b)) := by
  obtain ⟨v,rfl⟩ := hx
  let b : I → Bool := fun i => decide (w ≤ (v i).val)
  let a : I → ℕ := fun i => if b i then (v i).val-w else (v i).val
  have ha (i : I) : a i < w := by
    have := (v i).val_lt
    simp only [a,b,decide_eq_true_eq]
    split <;> omega
  refine ⟨b,fun i => ↑(a i),?_⟩
  rw [Cell.box,Cell.box,splitPoint,add_assoc,← map_add]
  congr 2
  funext i
  rw [Pi.add_apply,Cell.castBox,Cell.castBox,ZMod.val_natCast_of_lt (ha i)]
  simp only [a,b,decide_eq_true_eq]
  split
  · rw [← Nat.cast_add,Nat.add_sub_of_le (by assumption)]
  rw [zero_add]

end Atlas

end AH.Mosaic
