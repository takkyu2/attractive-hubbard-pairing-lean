module

public import Pairing.RayPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coordinate tests for periodic axial distances and changes of frame -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

open QXY.Dipole
variable {r : ℕ} {x y z : Coord n} {p q : Site n} {A B : Cell n}

theorem vertical_le : vertical x y ≤ r ↔ ∃ i : ℤ, i.natAbs ≤ r ∧ x + i = y := by
  constructor
  · intro h
    obtain ⟨i,j,hi,_,he⟩ := spot_surj h
    exact ⟨i,hi,congrArg Prod.fst he⟩
  rintro ⟨i,hi,rfl⟩
  have he := spot_dist (x,0) hi (j := 0) (by simp)
  simpa [vertical,spot,project] using he

theorem pair_max (p q : Site n) :
    dist p q = max (vertical p.1 q.1) (vertical p.2 q.2) := by
  apply le_antisymm
  · obtain ⟨i,hi,h₁⟩ := vertical_le.mp (le_max_left (vertical p.1 q.1) (vertical p.2 q.2))
    obtain ⟨j,hj,h₂⟩ := vertical_le.mp (le_max_right (vertical p.1 q.1) (vertical p.2 q.2))
    have he : spot p i j = q := Prod.ext h₁ h₂
    exact (congrArg (dist p) he.symm).trans_le (spot_dist p hi hj)
  obtain ⟨i,j,hi,hj,he⟩ := spot_surj (le_refl (dist p q))
  exact max_le (vertical_le.mpr ⟨i,hi,congrArg Prod.fst he⟩)
    (vertical_le.mpr ⟨j,hj,congrArg Prod.snd he⟩)

theorem vertical_self : vertical x y = 0 ↔ x = y := by
  rw [← Nat.le_zero,vertical_le]
  constructor
  · rintro ⟨i,hi,h⟩
    simpa [show i = 0 by omega] using h
  intro h
  exact ⟨0,by simp,by simpa⟩

theorem separation : gap A B = 0 ↔ A = B := by
  simp [gap,pair_max,vertical_self,Prod.ext_iff,and_assoc]

theorem slide (x y z : Coord n) : vertical (z+x) (z+y) = vertical x y := by
  apply Nat.le_antisymm <;> apply vertical_le.mpr
  · obtain ⟨i,hi,he⟩ := vertical_le.mp (le_refl (vertical x y))
    exact ⟨i,hi,by rw [add_assoc,he]⟩
  obtain ⟨i,hi,he⟩ := vertical_le.mp (le_refl (vertical (z+x) (z+y)))
  exact ⟨i,hi,add_left_cancel (a := z) (by rwa [add_assoc] at he)⟩

theorem reflect (x y : Coord n) : vertical (-x) (-y) = vertical x y := by
  have he := slide (-x) (-y) (x+y)
  rw [show x+y + -x = y by abel,show x+y + -y = x by abel] at he
  exact he.symm.trans (dist_symm ..)

theorem straight (ht : 2*t ≤ QXY.side n) : vertical 0 (t : Coord n) = t := by
  have hu : vertical 0 (t : Coord n) ≤ t := vertical_le.mpr ⟨t,by simp,by simp⟩
  refine le_antisymm hu (le_of_not_gt fun hl => ?_)
  obtain ⟨i,hi,he⟩ := vertical_le.mp (le_refl (vertical 0 (t : Coord n)))
  have hh : spot (0 : Site n) i 0 = spot 0 t 0 := by
    simpa [spot,project] using he
  have hx := spot_unique (r := vertical 0 (t : Coord n)) (r' := t)
    (by omega) hi (by simp) (by simp) (by simp) hh
  omega

end AH.Cubic.RayPath
