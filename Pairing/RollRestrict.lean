module

public import Pairing.RollTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A local potential on a face of the Boolean cube extends by ignoring missing names -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Roll
open Function

variable {I A X E : Type} [Fintype I] [Fintype A] [Fintype X] [Fintype E]
  {a : I × I → ℝ} {U : Finset I → ℝ} {S R T : Finset I}
  {i j : I} {W : I → A → X → ℝ} {G : Graph I A X E}
  {V : (I → A) → (I → X) → Finset I → ℝ}
  {l : I → A} {f : I → X}

structure BoundedOn (a : I × I → ℝ) (U : Finset I → ℝ) (T : Finset I) : Prop where
  pos : ∀ e, 0 ≤ a e
  single : ∀ i ∈ T, ∀ S ⊆ T, i ∉ S → |change U i S| ≤ a (i,i)
  mixed : ∀ i ∈ T, ∀ j ∈ T, ∀ S ⊆ T, i ≠ j → i ∉ S → j ∉ S →
    |change (change U i) j S| ≤ a (i,j)

def restrict (U : Finset I → ℝ) (T S : Finset I) := U (S ∩ T)

omit [Fintype I] in
theorem step_in (hi : i ∈ T) :
    change (restrict U T) i S = change U i (S ∩ T) := by
  simp only [change,restrict,insert_inter_of_mem hi]

omit [Fintype I] in
theorem step_out (hi : i ∉ T) : change (restrict U T) i S = 0 := by
  simp only [change,restrict,insert_inter_of_notMem hi,sub_self]

omit [Fintype I] in
theorem BoundedOn.extend (h : BoundedOn a U T) : Bounded a (restrict U T) := by
  refine ⟨h.pos,?_,?_⟩
  · intro i S hS
    by_cases hi : i ∈ T
    · rw [step_in hi]
      exact h.single _ hi _ inter_subset_right (fun h => hS (mem_inter.mp h).1)
    rw [step_out hi,abs_zero]
    exact h.pos _
  intro i j S hij hi hj
  by_cases he : i ∈ T
  · have hs : change (restrict U T) i = restrict (change U i) T :=
      funext fun _ => step_in he
    rw [hs]
    by_cases hf : j ∈ T
    · rw [step_in hf]
      exact h.mixed _ he _ hf _ inter_subset_right hij
        (fun h => hi (mem_inter.mp h).1) (fun h => hj (mem_inter.mp h).1)
    rw [step_out hf,abs_zero]
    exact h.pos _
  rw [change,step_out he,step_out he,sub_self,abs_zero]
  exact h.pos _

end AH.Roll
