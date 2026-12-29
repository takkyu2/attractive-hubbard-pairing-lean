module

public import Pairing.Depth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Embedding all translates of a smaller periodic box into a lattice -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cell
open Spectral Split

variable {X I : Type} [AddCommGroup X] (n : ℕ) {m : ℕ}
def castBox (y : Torus I m) : Torus I n := fun i => ((y i).val : ZMod n)

variable {n} [NeZero n] [NeZero m] {δ : I → X} (g : Grid δ n)
def box (m : ℕ) (x : X) (y : Torus I m) := x + g.lay (castBox n y)
def coord (x z : X) := g.lay.symm (z-x)
def periodic (I : Type) (n : ℕ) [NeZero n] : Grid (@axis I n) n :=
  ⟨AddEquiv.refl _,fun _ => rfl⟩

omit [NeZero n] [NeZero m] in
theorem coord_box (x : X) (y : Torus I m) : coord g x (box g m x y) = castBox n y := by
  rw [coord,box,add_sub_cancel_left,AddEquiv.symm_apply_apply]

omit [NeZero n] in
theorem coord_step (x z : X) (i : I) :
    coord g x (z+δ i) = coord g x z + axis n i := by
  rw [coord,coord,show z+δ i-x = z-x+δ i by abel,map_add,← g.along,AddEquiv.symm_apply_apply]

omit [NeZero n] in
theorem castBox_val (hm : m ≤ n) (y : Torus I m) (i : I) :
    (castBox n y i).val = (y i).val := ZMod.val_natCast_of_lt (lt_of_lt_of_le (y i).val_lt hm)

omit [NeZero n] in
theorem box_inj (hm : m ≤ n) (x : X) : Function.Injective (box g m x) := by
  intro y z h
  have he := congrArg (coord g x) h
  rw [coord_box,coord_box] at he
  funext i
  apply ZMod.val_injective m
  rw [← castBox_val hm y i,← castBox_val hm z i,he]

omit [NeZero m] in
theorem inside {x z : X} (hm : ∀ i, (coord g x z i).val < m) :
    z ∈ Set.range (box g m x) := by
  let y : Torus I m := fun i => ((coord g x z i).val : ZMod m)
  have h : castBox n y = coord g x z := by
    funext i
    simp only [castBox,y,ZMod.val_natCast_of_lt (hm i),ZMod.natCast_zmod_val]
  exact ⟨y,by rw [box,h,coord,AddEquiv.apply_symm_apply,add_sub_cancel]⟩

theorem box_mem_iff (hm : m ≤ n) (x z : X) :
    z ∈ Set.range (box g m x) ↔ ∀ i, (coord g x z i).val < m := by
  refine ⟨?_,inside g⟩
  rintro ⟨y,rfl⟩ i
  rw [coord_box,castBox_val hm]
  exact (y i).val_lt

omit [NeZero n] in
theorem box_step (hm : 1 < m) (x : X) (y : Torus I m) (i : I)
    (hi : (y i).val + 1 < m) :
    box g m x (y+axis m i) = box g m x y + δ i := by
  have : Fact (1 < m) := ⟨hm⟩
  have he : castBox n (y+axis m i) = castBox n y + axis n i := by
    funext j
    by_cases h : j = i
    · subst j
      simp [castBox,axis,ZMod.val_add,ZMod.val_one,Nat.mod_eq_of_lt hi]
    simp [castBox,axis,h]
  rw [box,box,he,map_add,g.along,add_assoc]

omit [NeZero n] in
theorem box_wrap (hm : 1 < m) (y : Torus I m) (i : I)
    (hi : ¬ (y i).val + 1 < m) :
    (y i).val = m-1 ∧ ((y+axis m i) i).val = 0 := by
  have : Fact (1 < m) := ⟨hm⟩
  have he := (y i).val_lt
  have hn : (y i).val+1 = m := by omega
  refine ⟨by omega,?_⟩
  simp [axis,ZMod.val_add,ZMod.val_one,hn]

end AH.Cell
