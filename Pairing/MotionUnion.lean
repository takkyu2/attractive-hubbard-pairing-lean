module

public import Pairing.MotionIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Union bounds and removing forbidden events at fixed endpoints -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
variable [Fintype B] {u : B → ℝ}

variable {P Q E : Word B I → Prop}

theorem union_le {J : Type} [Fintype J] (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b)
    (F : J → Word B I → Prop) (h : ∀ w, E w → ∃ j, F j w) :
    restricted r u E ≤ ∑ j, restricted r u (F j) := by
  unfold restricted
  rw [sum_comm (s := (univ : Finset J))]
  apply sum_le_sum
  intro w _
  have h₀ (j : J) : 0 ≤ if F j w then law r u w else 0 := by
    split; exact law_nn hr hu _; exact le_rfl
  by_cases he : E w
  · obtain ⟨j,hj⟩ := h _ he
    apply le_trans _ (single_le_sum (fun j _ => h₀ j) (mem_univ j))
    rw [ite_eq_left he,ite_eq_left hj]
  rw [ite_eq_right he]
  exact sum_nonneg fun j _ => h₀ j

theorem union_pair (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b)
    (h : ∀ w, E w → P w ∨ Q w) :
    restricted r u E ≤ restricted r u P + restricted r u Q := by
  unfold restricted
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have he := h w
  have hp := law_nn hr hu w
  split_ifs <;> first | linarith only [hp] | exact (by exfalso; apply ‹¬ Q w›; exact (he ‹E w›).resolve_left ‹¬ P w›)

theorem retain (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b)
    (h : ∀ w, E w → ¬ P w → Q w) :
    restricted r u E - restricted r u P ≤ restricted r u Q := by
  rw [sub_le_iff_le_add']
  exact union_pair hr hu fun w hw => or_iff_not_imp_left.mpr (h w hw)

theorem retain_end (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b) (y : X)
    (h : ∀ w, dest δ w = y → ¬ P w → Q w) :
    massAt δ r u y - restricted r u (fun w => P w ∧ dest δ w = y) ≤
      restricted r u (fun w => Q w ∧ dest δ w = y) :=
  retain (E := fun w => dest δ w = y) hr hu
    (fun _ he hn => ⟨h _ he (fun hp => hn ⟨hp,he⟩),he⟩)

end AH.Census.Group.Heat.Motion
