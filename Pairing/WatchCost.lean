module

public import Pairing.WatchLog
public import Pairing.ShadeTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit single-walk cap and fee for the planar background test -/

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
local notation "s₀" => (fun b => before d (d b))
local notation "d₁" => Fintype.card I

theorem due_nn (hu : ∀ b, 0 ≤ u b) (d : B → ℕ) (a : ℝ) (b : B) :
    0 ≤ due d u a b := by
  unfold due; split; exact hu b; exact le_rfl

theorem due_total (hu : ∀ b, 0 ≤ u b) (d : B → ℕ) (a : ℝ) :
    ∑ b, due d u a b ≤ Θ := by
  apply sum_le_sum
  intro b _
  unfold due; split; exact le_rfl; exact hu b

omit [NeZero L] in
theorem wake_nn (hu : ∀ b, 0 ≤ u b) : 0 ≤ wake g d u a p z w :=
  sum_nonneg fun _ _ => mul_nonneg (due_nn hu _ _ _) (shade_nn g _ _ _)

def logCost (I : Type) [Fintype I] (a T : ℝ) :=
  scaleCost I * (2*(Real.log (max a T) - Real.log a))

omit [NeZero L] in
theorem wake_cap (h₂ : d₁ = 2) (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b)
    (hm : ∀ b, u b ≤ 1) (ha : 1 ≤ a) :
    wake g d u a p z w ≤ logCost I a Θ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (log_cap hd hu hm ha) (scaleCost_pos I).le)
  rw [Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  have ht : 0 ≤ t₀ b := sum_nonneg fun _ _ => hu _
  apply (mul_le_mul_of_nonneg_left (shade_height g p (t₀ b) _) (due_nn hu d a b)).trans_eq
  rw [h₂,Real.sq_sqrt ht]; ring

variable {V W : Type} (path : Word V I → Word W I → Word B I)
    (shift : Word V I → Word W I → X)

omit [NeZero L] in
theorem wake_signal (x : X) (m : Word V I) (n : Word W I) :
    wake g d u a p (x+shift m n) (path m n) =
      signal g (fun b => max a (t₀ b)) (fun b _ _ => due d u a b)
        (fun b m n => shift m n + walked δ (s₀ b) (path m n)) p x m n := by
  apply sum_congr rfl
  intro b _
  dsimp only
  by_cases h : a ≤ t₀ b
  · rw [max_eq_right h,add_assoc]
  simp only [due,ite_eq_right h,zero_mul]

end AH.Census.Group.Heat.Motion
