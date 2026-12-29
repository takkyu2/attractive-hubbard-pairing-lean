module

public import Pairing.MosaicGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Each fiber contains a full counting box and lies inside a box of doubled width -/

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
local notation "π₁" => A.locate g o w

def vertex (w : ℕ) (c : C) : X :=
  o + g.lay (fun i => (corner w (A.view c i) : ZMod L))

theorem origin (w : ℕ) (c : C) (i : I) :
    Cell.coord g o (A.vertex g o w c) i = (corner w (A.view c i) : ZMod L) := by
  rw [Cell.coord,vertex,add_sub_cancel_left,g.lay.symm_apply_apply]

variable [NeZero L] (h : Mesh L n w)
include h

omit [NeZero L] in
theorem parcel_here (b : QXY.Coord n) (a : ℕ) (ha : a < w) :
    parcel n w ((corner w b:ZMod L)+(a:ZMod L)) = b := by
  have hu := (Nat.mul_le_mul_right w b.val_lt).trans h.fits
  rw [Nat.succ_mul] at hu
  have hk : b.val*w + a < L := by omega
  have he : (b.val*w+a)/w = b.val := by
    apply Nat.le_antisymm
    · rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul h.pos,Nat.succ_mul]
      omega
    exact (Nat.le_div_iff_mul_le h.pos).mpr (by omega)
  have := b.val_lt
  apply ZMod.val_injective (QXY.side n)
  rw [parcel_val,corner,← Nat.cast_add,ZMod.val_natCast_of_lt hk,he,min_eq_left (by omega)]

omit [NeZero L] in
theorem inner [NeZero w] {c : C} (hx : x ∈ Set.range (Cell.box g w (A.vertex g o w c))) :
    π₁ x = c := by
  obtain ⟨u,rfl⟩ := hx
  apply A.view.injective
  funext i
  rw [axis,Cell.coord,Cell.box,add_sub_right_comm,map_add,g.lay.symm_apply_apply,Pi.add_apply]
  rw [← Cell.coord,origin]
  exact parcel_here h _ _ (u i).val_lt

theorem outer (x : X) : x ∈ Set.range (Cell.box g (2*w) (A.vertex g o w (π₁ x))) := by
  apply Cell.inside
  intro i
  have hr := h.bounds (Cell.coord g o x i)
  have ht : Cell.coord g (A.vertex g o w (π₁ x)) x i =
      ((Cell.coord g o x i).val - corner w (parcel n w (Cell.coord g o x i)) : ℕ) := by
    rw [Nat.cast_sub hr.1,ZMod.natCast_zmod_val,← A.axis g o x w i,← A.origin g o w (π₁ x) i]
    unfold Cell.coord
    rw [← Pi.sub_apply,← map_sub,sub_sub_sub_cancel_right]
  rw [ht,ZMod.val_natCast_of_lt (by have := h.large; omega)]
  omega

end Atlas

end AH.Mosaic
