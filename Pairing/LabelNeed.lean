module

public import Pairing.LabelPin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Only the ordinary cells see the change in demand -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray


variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

variable {a : I → Tag Y E C} {b : I → Bool} {w : I → Option Bool}
  {s : Option Bool} {i : I} {z : Bool}

def debit (u v : E → C) (p : Bool → C) (d : Y → C) (a : I → Tag Y E C) :=
  Tie.profile (receipt u v p a (shut I) (fun _ => false)) - Tie.profile (sticky a d)

def privateOK (u v : E → C) (p : Bool → C) (d : Y → C) (a : I → Tag Y E C) :=
  ∀ y, debit u v p d a (.inl y) = 0

def demand (u v : E → C) (p : Bool → C) (d : Y → C) (a : I → Tag Y E C) :=
  fun c => debit u v p d a (.inr c)

variable (u v : E → C) (p : Bool → C) (d : Y → C)

omit [Fintype I] [Fintype Y] [Fintype E] [Fintype C] in
theorem pin_left (s : Option Bool) (y : Y) :
    Tie.change (target Y p) s (.inl y) = 0 := by
  cases s <;> simp [Tie.stay,Tie.shift,Tie.point,target]

omit [Fintype I] [Fintype Y] [Fintype E] [Fintype C] in
theorem pin_right (s : Option Bool) (c : C) :
    Tie.change (target Y p) s (.inr c) = Tie.change p s c := by
  cases s <;> simp [Tie.stay,Tie.shift,Tie.point,target]

omit [Fintype I] [Fintype C] [Fintype Y] in
theorem div_left (t : E → ℤ) (y : Y) :
    Tie.div (target Y u) (target Y v) t (.inl y) = 0 := by
  simp [Tie.div,Finset.sum_apply,Tie.point,target]

omit [Fintype I] [Fintype C] [Fintype Y] in
theorem div_right (t : E → ℤ) (c : C) :
    Tie.div (target Y u) (target Y v) t (.inr c) = Tie.div u v t c := by
  simp [Tie.div,Finset.sum_apply,Tie.point,target]

omit [Fintype C] in
theorem ledger (h : Opened a w s) (b : I → Bool) :
    Tie.profile (receipt u v p a w b) = Tie.profile (sticky a d) ↔
    privateOK u v p d a ∧ Tie.div u v (flow a b) = demand u v p d a - Tie.change p s := by
  rw [switched,h.profile,sub_eq_iff_eq_add,sub_eq_iff_eq_add]
  constructor
  · intro he
    unfold privateOK demand debit
    constructor
    · intro y
      rw [he,Pi.sub_apply,Pi.add_apply,Pi.add_apply,pin_left,div_left]
      ring
    funext c
    rw [he,Pi.sub_apply,Pi.sub_apply,Pi.add_apply,Pi.add_apply,pin_right,div_right]
    ring
  rintro ⟨h₁,h₂⟩
  unfold privateOK debit at h₁
  unfold demand debit at h₂
  funext x
  rcases x with y|c
  · simpa only [Pi.add_apply,pin_left,div_left,add_zero] using sub_eq_zero.mp (h₁ y)
  rw [Pi.add_apply,Pi.add_apply,pin_right,div_right,h₂,Pi.sub_apply,Pi.sub_apply]
  ring

end AH.Label
