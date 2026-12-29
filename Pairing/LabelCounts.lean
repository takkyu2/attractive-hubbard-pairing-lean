module

public import Pairing.LabelRows
import Mathlib.Tactic.Ring

/-! # Numbers reaching either end can be read without conditioning on the current -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray


variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

variable (g : I → Option E) (b : I → Bool) (e : E)

def hit (z : Bool) := (univ.filter fun i => g i = some e ∧ b i = z).card

omit [Fintype Y] [Fintype C] [Fintype E] in
theorem hit_eq (z : Bool) : hit g b e z =
    (univ.filter (fun j : Fin (N g e) => vote g b e j = z)).card := by
  have he := Equiv.sum_comp (row g e) (fun i => if b i.val = z then (1:ℕ) else 0)
  change (∑ j : Fin (N g e), if vote g b e j = z then (1:ℕ) else 0) = _ at he
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at he
  rw [he,hit]
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  symm
  refine card_bij (fun i _ => i.val)
    (fun i hi => mem_filter.mpr ⟨mem_univ _,i.property,(mem_filter.mp hi).2⟩)
    (fun _ _ _ _ he => Subtype.ext he) ?_
  intro i hi
  exact ⟨⟨i,(mem_filter.mp hi).2.1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.2⟩,rfl⟩

omit [Fintype Y] [Fintype C] [Fintype E] in
theorem right : (hit g b e true:ℤ) = current g b e := by rw [hit_eq]; rfl

omit [Fintype Y] [Fintype C] [Fintype E] in
theorem left : (hit g b e false:ℤ) = (N g e:ℤ) - current g b e := by
  rw [← right,eq_sub_iff_add_eq,← Nat.cast_add]
  have he := card_filter_add_card_filter_not (s := univ) (p := fun j => vote g b e j = false)
  rw [hit_eq,hit_eq]
  exact_mod_cast (by simpa using he :
    (univ.filter (fun j => vote g b e j = false)).card +
    (univ.filter (fun j => vote g b e j = true)).card = N g e)

end AH.Label
