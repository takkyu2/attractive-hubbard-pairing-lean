module

public import Pairing.ContactTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Occupation mass along a moving profile centred on the mean line -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
open Stopping

variable {D : Finset (Log B I)} {S T : Finset B} {w : Word B I}
  {𝒮 : Finset (Finset B)} {F : Finset B → Word B I → Prop}

variable {A : Type} [Fintype A] (window : A → Finset B) (site : A → X) (dues : A → ℝ)

def shade (p : I → ℝ) (t : ℝ) (x : X) :=
  (64/Real.sqrt t)^Fintype.card I * Real.exp
    (3*d₀ - mileage g (x-project g (rounded p t))/Real.sqrt t)

def budget (p : I → ℝ) (u : B → ℝ) :=
  ∑ i, dues i * shade g p (elapsed u (window i)) (site i)

theorem shade_cost (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (hl : ∀ b, 2*d₀*u b ≤ 1)
    (h₁ : 4 ≤ elapsed u S) (h₂ : elapsed u S ≤ 4*(L:ℝ)^2) (x : X) :
    massAt δ (drift p) (keep S u) x ≤ shade g p (elapsed u S) x := by
  let t := elapsed u S
  have ht : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 4).trans h₁
  have hr := Real.sq_sqrt ht
  have hs : 1 ≤ Real.sqrt t/2 := by
    have he : 2 ≤ Real.sqrt t := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [hr]
      norm_num
      exact h₁
    linarith only [he]
  have hL : Real.sqrt t/2 ≤ L := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [hr]
    change t ≤ 4*(L:ℝ)^2 at h₂
    linarith only [h₂]
  have he : (Real.sqrt t/2)^2 ≤ ∑ b, keep S u b := by
    rw [keep_total]
    change (Real.sqrt t/2)^2 ≤ t
    linarith only [hr,ht]
  have he' : (∑ b, keep S u b) ≤ 4*(Real.sqrt t/2)^2 := by
    rw [keep_total]
    change t ≤ 4*(Real.sqrt t/2)^2
    linarith only [hr]
  have hm (b) := (mul_le_mul_of_nonneg_left (keep_le hu S b)
    (show 0 ≤ 2*d₀ by positivity)).trans (hl b)
  have h := round_kernel g hp (keep_nn hu _) hm hs hL he he' x
  rw [keep_total,show 32/(Real.sqrt t/2) = 64/Real.sqrt t by ring,
    show 2*(Real.sqrt t/2) = Real.sqrt t by ring] at h
  exact h

theorem budget_le (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (hl : ∀ b, 2*d₀*u b ≤ 1) (ha : ∀ i, 0 ≤ dues i)
    (h₁ : ∀ i, 0 < dues i → 4 ≤ elapsed u (window i)) (h₂ : ∀ i, 0 < dues i → elapsed u (window i) ≤ 4*(L:ℝ)^2) :
    potential window site dues δ (drift p) u ≤ budget g window site dues p u :=
  sum_le_sum fun i _ => by
    rcases (ha i).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (shade_cost g hp hu hl (h₁ i h) (h₂ i h) _) h.le

end AH.Census.Group.Heat.Motion
