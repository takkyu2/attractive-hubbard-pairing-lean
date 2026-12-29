module

public import Pairing.VeilMark
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One witness per radius and center for the cubic current comparison -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

open Cubic Label

theorem cube : Measure (@gap n) := ⟨Cubic.self,reverse,triangle⟩

variable {X₃ : Ω → Finset (Cell n)}

theorem types (k : ℕ) :
    Labels (fun i : ↥(allSpots (Cell n) k) => i.val.2) (fun i => rad i.val) 1 := by
  refine ⟨fun _ => Nat.succ_pos _,fun S r hr => ?_⟩
  rw [one_mul]
  refine (card_image_of_injOn ?_).symm.le
  intro i hi j hj he
  have hh := (hr i hi).trans (hr j hj).symm
  exact Subtype.ext (Prod.ext (Nat.succ.inj hh) he)

theorem Rare.cubic (h : Rare μ gap X₃ (p^2)) :
    ∃ (k : ℕ) (V : Ω → Finset ↥(allSpots (Cell n) k)),
      (∀ o, Sheltered (fun i => i.val.2) (fun i => rad i.val) (V o) (X₃ o)) ∧
        Grants μ V 1 (fun i => (p ^ rad i.val)^2) := by
  obtain ⟨E,k,hc,hj⟩ := h
  choose P hp hd hs using fun o => pick cube (lit E k o)
  refine ⟨k,marks P k,?_,payouts _ hj hp hd⟩
  intro o c h
  obtain ⟨i,hi⟩ := hc.covers _ _ h
  have he : (i,c) ∈ lit E k o :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hc.bound _ _ hi),mem_univ _⟩,hi⟩
  obtain ⟨t,ht,hd⟩ := hs o (i,c) he
  exact ⟨⟨t,(mem_filter.mp (hp o ht)).1⟩,mem_marks.mpr ht,
    hd.trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3))⟩

end AH.Veil
