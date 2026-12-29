module

public import Pairing.MosaicClose
public import Pairing.VeilSize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Axis descriptions of the two periodic max metrics -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

structure Atlas (I C : Type) (n : ℕ) (d : C → C → ℕ) where
  view : C ≃ (I → QXY.Coord n)
  dist_le : ∀ x y r, d x y ≤ r ↔ ∀ i, Close r (view x i) (view y i)

theorem dist_close (x y : Site n) (r : ℕ) :
    dist x y ≤ r ↔ Close r x.1 y.1 ∧ Close r x.2 y.2 := by
  constructor
  · intro h
    obtain ⟨u,v,hu,hv,e⟩ := Nat.find_spec (lifts x y)
    change sep u v = dist x y at e
    rw [← e] at h
    unfold sep at h
    rw [← hu,← hv]
    exact ⟨⟨v.1-u.1,Int.cast_sub ..,by omega⟩,⟨v.2-u.2,Int.cast_sub ..,by omega⟩⟩
  rintro ⟨⟨a,ha,he⟩,⟨b,hb,hf⟩⟩
  have hp : QXY.Ray.project n (pick x + (a,b)) = y := by
    rw [map_add,project_pick]
    ext <;> simp [QXY.Ray.project,ha,hb]
  refine (QXY.Ray.dist_le (project_pick x) hp).trans ?_
  rw [sep_symm]
  simp only [sep,Prod.fst_add,Prod.snd_add,add_sub_cancel_left]
  exact max_le he hf

def plane (n : ℕ) : Atlas Bool (Site n) n dist where
  view := {
    toFun := fun x a => QXY.coord a x
    invFun := fun f => (f false,f true)
    left_inv := fun _ => rfl
    right_inv := fun _ => by funext a; cases a <;> rfl }
  dist_le := by
    intro x y r
    rw [dist_close]
    exact ⟨fun h i => by cases i; exact h.1; exact h.2,fun h => ⟨h false,h true⟩⟩

def space (n : ℕ) : Atlas (Fin 3) (Cubic.Cell n) n Cubic.gap where
  view := {
    toFun := fun x => ![x.1.1,x.1.2,x.2]
    invFun := fun f => ((f 0,f 1),f 2)
    left_inv := fun _ => rfl
    right_inv := fun _ => by funext a; fin_cases a <;> rfl }
  dist_le := by
    intro x y r
    rw [Cubic.gap,Cubic.vertical,max_le_iff,dist_close,dist_close]
    exact ⟨fun h i => by fin_cases i; exact h.1.1; exact h.1.2; exact h.2.1,
      fun h => ⟨⟨h 0,h 1⟩,h 2,Close.refl ..⟩⟩

end AH.Mosaic
