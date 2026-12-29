module

public import Pairing.DyadWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Telescoping on clock bins in any injective order -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}
local notation "t₀" => timed d u

theorem time_add (hd : Function.Injective d) (b : B) :
    elapsed u (before d (d b + 1)) = t₀ b + u b := by
  have he : before d (d b + 1) = insert b (before d (d b)) := by
    ext i
    simp [before,le_iff_eq_or_lt,hd.eq_iff]
  rw [he,elapsed,sum_insert (by simp [before]),add_comm]
  rfl

theorem time_le (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b) (b : B) :
    t₀ b + u b ≤ Θ := by
  rw [← time_add hd]; exact elapsed_le hu _

theorem time_telescope (hd : Function.Injective d) (f : ℝ → ℝ) :
    ∑ b, (f (t₀ b + u b) - f (t₀ b)) = f Θ - f 0 := by
  let F (b) := f (t₀ b+u b) - f (t₀ b)
  have hh (k) : ∑ b ∈ before d k, F b = f (elapsed u (before d k)) - f 0 := by
    induction k with
    | zero => simp [before,elapsed]
    | succ k ih =>
      by_cases he : ∃ b, d b = k
      · obtain ⟨b,rfl⟩ := he
        have ht : before d (d b + 1) = insert b (before d (d b)) := by
          ext i
          simp [before,le_iff_eq_or_lt,hd.eq_iff]
        rw [time_add hd,ht,sum_insert (by simp [before]),ih]
        unfold F timed
        ring
      have ht : before d (k+1) = before d k := by
        ext b
        have hn : d b ≠ k := fun e => he ⟨_,e⟩
        simp only [before,mem_filter,mem_univ,true_and]
        omega
      rw [ht,ih]
  have ht : before d (univ.sup d + 1) = univ := by
    ext b
    exact mem_filter.trans ⟨fun h => h.1,fun h => ⟨h,Nat.lt_succ_of_le (le_sup h)⟩⟩
  simpa only [ht,F,elapsed] using hh (univ.sup d+1)

end AH.Census.Group.Heat.Motion
