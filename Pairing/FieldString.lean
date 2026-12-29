module

public import Pairing.PackedTime
import Mathlib.Tactic.Linarith

/-! # Ordered lists of sources and their concatenation -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock

variable {n m k : ℕ} {X : Type} [Fintype X]


variable {l q p : ℕ}

def stack (u : Fin k → Fin n) (v : Fin l → Fin m) : Fin (k+l) → Fin (n+m) :=
  Fin.append (Fin.castAdd m ∘ u) (Fin.natAdd n ∘ v)

theorem stack_left (u : Fin k → Fin n) (v : Fin l → Fin m) (i : Fin k) :
    stack u v (Fin.castAdd l i) = Fin.castAdd m (u i) := Fin.append_left ..

theorem stack_right (u : Fin k → Fin n) (v : Fin l → Fin m) (i : Fin l) :
    stack u v (Fin.natAdd k i) = Fin.natAdd n (v i) := Fin.append_right ..

theorem stack_sorted {u : Fin k → Fin n} {v : Fin l → Fin m}
    (hu : StrictMono u) (hv : StrictMono v) : StrictMono (stack u v) := by
  intro i j
  revert j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> intro j <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
    simp only [stack_left,stack_right,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd]
  · exact fun h => hu h
  · omega
  · omega
  intro h
  exact Nat.add_lt_add_left (hv (by omega : a < b)) _

structure Fields (F : Fin n → Single X) (u : Fin k → Fin n) (x : Fin k → X)
    (v : Fin l → Fin n) (y : Fin l → X) : Prop where
  up : StrictMono u
  down : StrictMono v
  apart : ∀ a b, u a ≠ v b
  create : ∀ a, F (u a) = (f (x a))ᵀ
  destroy : ∀ b, F (v b) = f (y b)
  rest : ∀ j, (∀ a, j ≠ u a) → (∀ b, j ≠ v b) → F j = 1

theorem Fields.stack {F : Fin n → Single X} {u : Fin k → Fin n} {x : Fin k → X}
    {v : Fin l → Fin n} {y : Fin l → X} {G : Fin m → Single X}
    {r : Fin q → Fin m} {a : Fin q → X} {s : Fin p → Fin m} {b : Fin p → X}
    (h : Fields F u x v y) (g : Fields G r a s b) :
    Fields (Fin.append F G) (stack u r) (Fin.append x a) (stack v s) (Fin.append y b) := by
  refine ⟨stack_sorted h.up g.up,stack_sorted h.down g.down,?_,?_,?_,?_⟩
  · intro i j
    revert j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro j <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [stack_left,stack_right,ne_eq,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
    · exact fun e => h.apart _ _ (Fin.ext e)
    · omega
    · omega
    intro e
    exact g.apart _ _ (Fin.ext (Nat.add_left_cancel e))
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [stack_left,stack_right,Fin.append_left,Fin.append_right,h.create,g.create]
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [stack_left,stack_right,Fin.append_left,Fin.append_right,h.destroy,g.destroy]
  intro j
  refine Fin.addCases (fun i hi hj => ?_) (fun i hi hj => ?_) j
  · rw [Fin.append_left]
    refine h.rest i (fun z e => hi (Fin.castAdd _ z) ?_) (fun z e => hj (Fin.castAdd _ z) ?_)
    all_goals rw [stack_left,e]
  rw [Fin.append_right]
  refine g.rest i (fun z e => hi (Fin.natAdd _ z) ?_) (fun z e => hj (Fin.natAdd _ z) ?_)
  all_goals rw [stack_right,e]

end AH.Sweep
