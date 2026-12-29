module

public import Pairing.ExcessList
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Only simultaneous nonzero observations need an admissible erasure -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Excess
open Heat.Motion

variable {Ω X : Type} {W : Ω → ℝ} {D E : Finset Ω} {a t γ : ℝ}
  {f : X → Ω → ℝ} {p : X → ℝ} {U : Finset X}

def live (D : Finset Ω) (f : X → Ω → ℝ) {k : ℕ} (o : Fin k → X) :=
  ∃ ω ∈ D, ∀ i, f (o i) ω ≠ 0

theorem live_only (ha : 0 ≤ a) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ (k : ℕ) (o : Fin k ↪ X), (∀ i, o i ∈ U) → live D f o →
      listed W D f o ≤ a * ∏ j, p (o j)) :
    ∀ V ⊆ U, term W D f V ≤ a * ∏ i ∈ V, p i := by
  refine set_of_list fun k o ho => ?_
  by_cases he : live D f o
  · exact h k o ho he
  apply le_trans _ (mul_nonneg ha (prod_nonneg fun _ _ => hp (o _)))
  apply sum_nonpos
  intro ω hω
  have h' : ¬ ∀ i, f (o i) ω ≠ 0 := fun h' => he ⟨ω,hω,h'⟩
  obtain ⟨j,hj⟩ := not_forall.mp h'
  rw [prod_eq_zero (mem_univ j) (not_not.mp hj),zero_mul]

theorem live_of_factor {k : ℕ} {o : Fin k → X} (h : live D (factor γ f) o) :
    live D f o := by
  obtain ⟨ω,hω,h'⟩ := h
  exact ⟨_,hω,fun i hi => h' i (by simp [factor,gainTest,hi])⟩

theorem list_tail (hw : ∀ ω, 0 ≤ W ω) (he : E ⊆ D) (ha : 0 ≤ a)
    (hγ : 0 ≤ γ) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ (k : ℕ) (o : Fin k ↪ X), (∀ i, o i ∈ U) → live D f o →
      listed W D (factor γ f) o ≤ a * ∏ j, p (o j))
    (hf : ∀ ω ∈ E, t ≤ ∑ i ∈ U, f i ω) :
    ∑ ω ∈ E, W ω ≤ a * Real.exp ((∑ i ∈ U, p i) - γ*t) :=
  large hw he ha hγ hp (live_only ha hp fun k o ho hh => h k o ho (live_of_factor hh)) hf

end AH.Census.Group.Excess
