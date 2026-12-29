module

public import Pairing.LabelForm
public import Pairing.LabelCounts
import Mathlib.Tactic.Positivity

/-! # Counting endpoint matchings with frozen private destinations -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray


variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

variable {a : I → Tag Y E C} {b : I → Bool} {w : I → Option Bool}
  {s : Option Bool} {i : I} {z : Bool}

def receipt (u v : E → C) (p : Bool → C) (a : I → Tag Y E C)
    (w : I → Option Bool) (b : I → Bool) (i : I) :=
  ask u v p (w i) (b i) (a i)

def sticky (a : I → Tag Y E C) (d : Y → C) (y : Y) : Y ⊕ C :=
  if ∃ i, a i = keep y then .inl y else .inr (d y)

def fits (u v : E → C) (p : Bool → C) (d : Y → C) (a : I → Tag Y E C)
    (w : I → Option Bool) (b : I → Bool) (r : I ≃ Y) :=
  ∀ i, accepts d (r i) (receipt u v p a w b i)

omit [Fintype Y] [Fintype C] [Fintype E] in
theorem match_iff : fits u v p d a w b r ↔
    Tie.Good (receipt u v p a w b) (sticky a d) r := by
  constructor
  · intro h i
    have hi := h i
    unfold sticky
    split
    next he =>
      obtain ⟨j,hj⟩ := he
      have hr := h j
      rw [receipt,hj] at hr
      have hj' := r.injective (show r i = r j from hr)
      rw [receipt,hj',hj]
      exact congrArg Sum.inl (congrArg r hj')
    next hn =>
      simp only [receipt] at hi ⊢
      have hh : a i ≠ keep (r i) := fun h => hn ⟨i,h⟩
      revert hi hh
      rcases a i with _|(_|(_|_)) <;> simp [accepts,ask,keep]
  intro h i
  rw [h i,sticky]
  split <;> exact rfl

def copies (a : I → Tag Y E C) (d : Y → C) := Tie.copies I (sticky a d)

omit [Fintype C] [Fintype E] in
theorem copies_nn (a : I → Tag Y E C) (d : Y → C) : 0 ≤ copies a d := by
  unfold copies Tie.copies
  split
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  exact le_rfl

end AH.Label
