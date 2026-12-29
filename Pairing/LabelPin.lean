module

public import Pairing.LabelDiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Opening one specified reserve on a shared list of labels -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray


variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

variable {a : I → Tag Y E C} {b : I → Bool} {w : I → Option Bool}
  {s : Option Bool} {i : I} {z : Bool}

def shut (I : Type) : I → Option Bool := fun _ => none
def cut (i : I) (z : Bool) (j : I) := if i = j then some z else none

def Opened (a : I → Tag Y E C) (w : I → Option Bool) : Option Bool → Prop
  | none => w = shut I
  | some z => ∃ i, a i = pin z ∧ w = cut i z

def hasPins (a : I → Tag Y E C) := ∀ z, ∃ i, a i = pin z

def selected (a : I → Tag Y E C) (s : Option Bool) :=
  match s with
  | none => shut I
  | some z => if h : ∃ i, a i = pin z then cut h.choose z else shut I

omit [Fintype Y] [Fintype E] [Fintype C] in
theorem hasPins.opens (h : hasPins a) (s : Option Bool) : Opened a (selected a s) s := by
  cases s with
  | none => rfl
  | some z =>
    rw [selected,dite_eq_left (h z)]
    exact ⟨_,(h z).choose_spec,rfl⟩

omit [Fintype I] [Fintype Y] [Fintype E] [Fintype C] in
theorem Opened.permits (h : Opened a w s) (i : I) : allowed (a i) (w i) := by
  intro z hz
  cases s with
  | none => rw [show w = shut I from h] at hz; cases hz
  | some k =>
    obtain ⟨j,hj,rfl⟩ := h
    unfold cut at hz
    split at hz
    next he => rw [← he,← Option.some.inj hz]; exact hj
    contradiction

omit [Fintype Y] [Fintype C] [Fintype E] in
theorem Opened.profile (h : Opened a w s) (u v : E → C) (p : Bool → C) (b : I → Bool) :
    Tie.profile (receipt u v p a w b) =
      Tie.profile (receipt u v p a (shut I) b) - Tie.change (target Y p) s := by
  cases s with
  | none => rw [show w = shut I from h,Tie.stay,sub_zero]
  | some z =>
    obtain ⟨i,hi,rfl⟩ := h
    rw [eq_sub_iff_add_eq,← eq_sub_iff_add_eq',Tie.profile,Tie.profile,← sum_sub_distrib,
      sum_eq_single_of_mem i (mem_univ i)]
    · rw [Tie.shift,receipt,receipt,hi,cut,ite_eq_left rfl]
      simp [pin,ask,shut,Tie.exit,target]
    intro j _ hj
    rw [receipt,receipt,cut,ite_eq_right hj.symm]
    exact sub_self _

end AH.Label
