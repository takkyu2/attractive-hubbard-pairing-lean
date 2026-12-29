module

public import Pairing.MosaicTile
public import Pairing.FixedStock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting physical sites with a prescribed coarse location, including the shortcut -/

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
local notation "π₁" => A.locate g o w

open Veil Swarm Sweep.Beacon
variable {d' : C → C → ℕ} {B : ℕ} {c : C} {z : X}
variable [NeZero L]

def area (π : X → C) (d : C → C → ℕ) (r : ℕ) (c : C) :=
  univ.filter fun x => d (π x) c ≤ r

omit [NeZero L] [Fintype I] [AddCommGroup X] in
theorem in_area {π : X → C} : x ∈ area π d r c ↔ d (π x) c ≤ r := by simp [area]

variable [Fintype C] [NeZero w] (h : Mesh L n w) (hg : Growth d' B)
include h hg in
theorem area_le (r : ℕ) (c : C) :
    (area π₁ d' r c).card ≤ B*(2*r+1)^4*(2*w)^Fintype.card I := by
  let F (a : C) := univ.image (Cell.box g (2*w) (A.vertex g o w a))
  have hF (a : C) : (F a).card ≤ (2*w)^Fintype.card I :=
    card_image_le.trans_eq (by rw [card_univ,torus_card])
  have hs : area π₁ d' r c ⊆ (diskAt d' c r).biUnion F := by
    intro x hx
    obtain ⟨i,hi⟩ := A.outer g o h x
    exact mem_biUnion.mpr ⟨π₁ x,mem_diskAt.mpr (in_area.mp hx),mem_image.mpr ⟨i,mem_univ _,hi⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ((sum_le_sum fun a _ => hF a).trans ?_))
  rw [sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (hg _ _)

omit [NeZero L] [Fintype I] [Fintype X] [Fintype C] in
theorem covers_shift (hc : Covers g w z x) : inBox g (↑(4*w:ℕ)) (x-z) := by
  obtain ⟨v,rfl⟩ := hc
  refine ⟨fun i => ↑(v i).val,?_,fun i => ?_⟩
  · rw [Cell.box,add_sub_cancel_left,Census.Group.Heat.Motion.project]
    congr 1
    funext i
    simp [Cell.castBox]
  simp only [Int.cast_natCast,Nat.abs_cast]
  exact Nat.cast_le.mpr (v i).val_lt.le

end Atlas

end AH.Mosaic
