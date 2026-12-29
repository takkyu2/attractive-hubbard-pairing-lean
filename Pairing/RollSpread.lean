module

public import Pairing.RollGrad
import Mathlib.Tactic.Linarith

/-! # Carriers and uniform bounds for the individual differences -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Roll
open Function

variable {I A Ω E : Type} [Fintype I] {p : I → ℕ} {d : I → I → ℕ} {a : I × I → ℝ}
    {U : Finset I → ℝ} {S : Finset I}

def carrier (p : I → ℕ) (d : I → I → ℕ) (e : I × I) :=
  insert e.1 (insert e.2 (closer p d e.1 e.2))

theorem local_term {V : Finset I → ℝ} {e : I × I}
    (h : ∀ T ⊆ carrier p d e, U T = V T) : term p d U e = term p d V e := by
  have h' (T : Finset I) (ht : T ⊆ insert e.2 (closer p d e.1 e.2)) :
      change U e.1 T = change V e.1 T := by
    have hu : T ⊆ carrier p d e := ht.trans (subset_insert ..)
    exact congrArg₂ (· - ·) (h _ (insert_subset (mem_insert_self ..) hu)) (h _ hu)
  unfold term
  rw [h' _ (empty_subset _)]
  have h₂ : change (change U e.1) e.2 (closer p d e.1 e.2) =
      change (change V e.1) e.2 (closer p d e.1 e.2) := by
    exact congrArg₂ (· - ·) (h' _ Subset.rfl) (h' _ (subset_insert ..))
  rw [h₂]

structure Bounded (a : I × I → ℝ) (U : Finset I → ℝ) : Prop where
  pos : ∀ e, 0 ≤ a e
  single : ∀ i S, i ∉ S → |change U i S| ≤ a (i,i)
  mixed : ∀ i j S, i ≠ j → i ∉ S → j ∉ S → |change (change U i) j S| ≤ a (i,j)

theorem Bounded.part (h : Bounded a U) (p : I → ℕ) (d : I → I → ℕ) (e : I × I) :
    |term p d U e| ≤ a e := by
  rcases e with ⟨i,j⟩
  have hs : i ∉ earlier p i := by simp [earlier,before]
  by_cases he : j = i
  · subst j
    simpa only [term,ite_true,ite_eq_right hs,add_zero] using h.single i ∅ (by simp)
  simp only [term,ite_eq_right he,zero_add]
  split
  · exact h.mixed i j _ (Ne.symm he)
      (fun hi => hs (mem_filter.mp hi).1) (by simp [closer,before])
  simpa only [abs_zero] using h.pos (i,j)

end AH.Roll
