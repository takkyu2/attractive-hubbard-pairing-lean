module

public import Pairing.TurnRule
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Cost of reserving any prescribed set of bins against simultaneous moves -/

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
local notation "d₀" => (Fintype.card I : ℝ)
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

local notation "p₁" => drift p
variable {D E F G : ℝ}

def reserved (S : Finset B) (w : Word B I) := ∀ b ∈ S, w b = none

theorem paid_chance (p : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ e, move e * chance (drift p) t e ≤ (2*d₀*t) * ∑ e, chance (drift p) t e := by
  have he : ∑ e, move e * chance (drift p) t e = Real.exp (-(intensity (drift p))*t) * (t * intensity (drift p)) := by
    rw [Fintype.sum_option]
    simp [move,chance,← Finset.mul_sum,intensity]
  rw [he,chance_sum,drift_total]
  have h : 0 ≤ t*(2*d₀) := by positivity
  have he' := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := (1:ℝ)) h)
    (show 0 ≤ 2*d₀*t*Real.exp (-(2*d₀)*t) by positivity)
  linarith only [he']

theorem paid_move (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b) (b : B) :
    restricted p₁ u (fun w => w b ≠ none) ≤ 2*d₀*u b := by
  have he : restricted p₁ u (fun w => w b ≠ none) = ∑ w, move (w b)*law p₁ u w := by
    apply sum_congr rfl
    intro w _
    by_cases hw : w b = none <;> simp [move,hw]
  rw [he]
  refine le_trans (one_paid (P := fun b => chance p₁ (u b)) b
    (fun _ => chance_nn (drift_nn hp) (hu _)) move_nn (paid_chance p (hu b))) ?_
  exact mul_le_of_le_one_right (mul_nonneg (by positivity) (hu _)) (law_le (drift_nn hp) hu)

theorem reserved_tail (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b) (S : Finset B) :
    restricted p₁ u (fun w => ¬reserved S w) ≤ 2*d₀*elapsed u S := by
  apply (union_le (drift_nn hp) hu (fun b : S => fun w => w b.val ≠ none) ?_).trans
  · apply (sum_le_sum fun b _ => paid_move hp hu b.val).trans_eq
    rw [← Finset.mul_sum,elapsed]
    exact congrArg _ (Finset.sum_attach S u)
  intro w hw
  unfold reserved at hw
  push Not at hw
  obtain ⟨b,hb,h⟩ := hw
  exact ⟨⟨b,hb⟩,h⟩

theorem reserved_penalty (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (S : Finset B) : penalty δ u p y (reserved S) (2*d₀*elapsed u S) :=
  penalty.raw hp hu (reserved_tail hp hu S)

end AH.Census.Group.Heat.Motion
