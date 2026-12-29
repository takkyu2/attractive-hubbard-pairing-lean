module

public import Pairing.AxisScore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # With a fixed label list each row ends on a definite plane -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas Stack

variable {I Y E C K : Type} {u v : E → C} {p : Bool → K × C}
  {d : Y → K × C} {r : I ≃ Y} {a : I → Tag Y (K × E) (K × C)}
  {b : I → Bool} {i : I} {k : K}
local notation "u₀" => Stack.lift K u
local notation "v₀" => Stack.lift K v
local notation "q₀" => fits u₀ v₀ p d a (shut I)

def slot (p : Bool → K × C) (d : Y → K × C) : Tag Y (K × E) (K × C) → K
  | .inl y => (d y).1
  | .inr (.inl c) => c.1
  | .inr (.inr (.inl z)) => (Tie.exit p none z).1
  | .inr (.inr (.inr e)) => e.1

local notation "s₀" => slot p d

theorem slot_eq (h : q₀ b r) (i : I) : (d (r i)).1 = s₀ (a i) := by
  have he := h i
  unfold receipt shut at he
  rcases ht : a i with y | (c | (z | e)) <;> rw [ht] at he
  · change y = r i at he
    rw [he]
    rfl
  · exact congrArg Prod.fst he.symm
  · exact congrArg Prod.fst he.symm
  · change endCell u₀ v₀ e (b i) = d (r i) at he
    rw [← he]
    cases b i <;> rfl

abbrev Tickets (u v : E → C) (p : Bool → K × C) (d : Y → K × C)
    (a : I → Tag Y (K × E) (K × C)) :=
  {q : (I ≃ Y) × (I → Bool) //
    fits (Stack.lift K u) (Stack.lift K v) p d a (shut I) q.2 q.1}

local notation "A₀" => Tickets u v p d a

def splice (k : K) (x y : A₀) : I ≃ Y where
  toFun i := if s₀ (a i) = k then x.val.1 i else y.val.1 i
  invFun z := if (d z).1 = k then x.val.1.symm z else y.val.1.symm z
  left_inv i := by
    by_cases h : s₀ (a i) = k
    · simp [h,slot_eq x.property]
    simp [h,slot_eq y.property]
  right_inv z := by
    by_cases h : (d z).1 = k
    · have he := slot_eq x.property (x.val.1.symm z)
      rw [Equiv.apply_symm_apply] at he
      simp [h,← he]
    have he := slot_eq y.property (y.val.1.symm z)
    rw [Equiv.apply_symm_apply] at he
    simp [h,← he]

def exchangeAt (k : K) (x y : A₀) : A₀ :=
  ⟨(splice k x y,fun i => if s₀ (a i) = k then x.val.2 i else y.val.2 i),by
    intro i
    by_cases h : s₀ (a i) = k
    · simpa only [receipt,splice,Equiv.coe_fn_mk,ite_eq_left h] using x.property i
    simpa only [receipt,splice,Equiv.coe_fn_mk,ite_eq_right h] using y.property i⟩

end AH.Label
