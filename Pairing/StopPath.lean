module

public import Pairing.StopShift
public import Pairing.StopMax
import Mathlib.Tactic.Positivity

/-! # First-hit decomposition for walks stopped before a prescribed endpoint -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}

open Stopping

def walked (δ : I → X) (S : Finset B) (w : Word B I) := ∑ b ∈ S, direction δ (w b)

def elapsed (u : B → ℝ) (S : Finset B) := ∑ b ∈ S, u b

variable [Fintype B] {u : B → ℝ} {p : Log B I} {w : Word B I}
  {D : Finset (Log B I)}

omit [Fintype B] in
theorem draw_sub (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b) : Subprob (draw r u) :=
  ⟨fun b v => chance_nn hr (hu b) v, fun _ => subprob _ _⟩

omit [Fintype I] in
theorem time_rest (u : B → ℝ) (S : Finset B) :
    ∑ b, quiet S u b = (∑ b, u b) - elapsed u S := by
  have e (b) : quiet S u b = u b - if b ∈ S then u b else 0 := by
    by_cases hb : b ∈ S <;> simp [quiet,hb]
  simp only [e,sum_sub_distrib,sum_ite_mem,univ_inter,elapsed]

theorem quiet_words (hw : law r (quiet p.1 u) w ≠ 0) : ∀ b ∈ p.1, w b = none := by
  intro b hb
  by_contra h
  exact hw (prod_eq_zero (mem_univ b) (by
    rw [quiet,ite_eq_left hb,zero_chance,ite_eq_right h]))

theorem swap_dest (hw : law r (quiet p.1 u) w ≠ 0) :
    dest δ (swap p w) = walked δ p.1 p.2 + dest δ w := by
  rw [dest,walked,dest,← univ_inter p.1,← sum_ite_mem,← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  by_cases hb : b ∈ p.1
  · rw [ite_eq_left hb,(agrees_swap p w).mpr (quiet_words hw) b hb,quiet_words hw b hb]
    simp [direction]
  simp [swap,hb]

theorem after_hit (r : Dir I → ℝ) (u : B → ℝ) (p : Log B I) (y : X) :
    ∑ w, (if Stopping.agrees p w then law r u w * (if dest δ w = y then 1 else 0) else 0) =
      prefixMass (draw r u) p * massAt δ r (quiet p.1 u) (y - walked δ p.1 p.2) := by
  rw [swap_sum,massAt]
  congr 1
  apply sum_congr rfl
  intro w _
  by_cases h : law r (quiet p.1 u) w = 0
  · simp [h]
  rw [swap_dest h,eq_sub_iff_add_eq,add_comm (dest δ w),mul_ite,mul_one,mul_zero]

theorem front_end (hd : Front D) (r : Dir I → ℝ) (u : B → ℝ) (y : X) :
    restricted r u (fun w => Stopping.present D w ∧ dest δ w = y) =
      ∑ p ∈ D, prefixMass (draw r u) p * massAt δ r (quiet p.1 u) (y - walked δ p.1 p.2) := by
  simp_rw [← after_hit]
  rw [sum_comm (s := D),restricted]
  refine sum_congr rfl fun w _ => ?_
  rw [hd.at_most w (fun _ => law r u w * (if dest δ w = y then 1 else 0))]
  by_cases h : Stopping.present D w <;> by_cases he : dest δ w = y <;> simp [h,he]

end AH.Census.Group.Heat.Motion
