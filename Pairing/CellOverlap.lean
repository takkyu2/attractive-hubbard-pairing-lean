module

public import Pairing.CellPacking
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Full periodic translates including nondivisible tori -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Swarm
open Spectral Cell

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {δ : I → X} {n w : ℕ} [NeZero w] (g : Grid δ n)

theorem cover_card (hw : 4*w ≤ n) (x : X) :
    (univ.filter fun z => Covers g w z x).card = (4*w) ^ Fintype.card I := by
  let f (i : Torus I (4*w)) := x - g.lay (castBox n i)
  have hf : Function.Injective f := by
    intro i j hij
    apply box_inj g hw 0
    simp only [box,zero_add]
    exact sub_right_inj.mp hij
  have he : (univ.filter fun z => Covers g w z x) = univ.image f := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_image,Covers,Set.mem_range,box,f]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,add_sub_cancel_right ..⟩
    rintro ⟨i,rfl⟩
    exact ⟨i,sub_add_cancel ..⟩
  rw [he,card_image_of_injective _ hf,card_univ,torus_card]

theorem clash_card (z : X) :
    (univ.filter (clash g w z)).card ≤ (2*(4*w)) ^ Fintype.card I := by
  let m := 4*w
  let b : Torus I n := fun _ => (m : ZMod n)
  let f (i : Torus I (2*m)) := z + g.lay (castBox n i - b)
  have he (y : X) (h : clash g w z y) :
      ∃ i j : Torus I m, z + g.lay (castBox n i) = y + g.lay (castBox n j) := by
    rcases h with rfl|⟨x,⟨i,hi⟩,⟨j,hj⟩⟩
    · exact ⟨0,0,rfl⟩
    exact ⟨i,j,hi.trans hj.symm⟩
  have sub : univ.filter (clash g w z) ⊆ univ.image f := by
    intro y hy
    obtain ⟨i,j,h⟩ := he _ (mem_filter.mp hy).2
    let u : Torus I (2*m) := fun a => (((i a).val + m - (j a).val : ℕ) : ZMod (2*m))
    have hu : castBox n u - b = castBox n i - castBox n j := by
      funext a
      have h₁ := (i a).val_lt
      have h₂ := (j a).val_lt
      simp only [Pi.sub_apply,castBox,u,b,ZMod.val_natCast_of_lt
        (by omega : (i a).val + m - (j a).val < 2*m)]
      rw [Nat.cast_sub (by omega :
          (j a).val ≤ (i a).val + m),Nat.cast_add]
      abel
    refine mem_image.mpr ⟨u,mem_univ _,?_⟩
    unfold f
    rw [hu,map_sub,← add_sub_assoc,h,
      add_sub_cancel_right]
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_univ,torus_card]))

end AH.Swarm
