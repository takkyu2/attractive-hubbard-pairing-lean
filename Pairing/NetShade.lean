module

public import Pairing.TurnGain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stability of the contact profile under rounding both parameters -/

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
local notation "t₀" => timed d u

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {p' : I → ℝ} {T' τ : ℝ} {ξ ξ' : I → ℤ}
local notation "ρ" => Real.sqrt τ
local notation "C₁" => Real.exp (4*d₀)

theorem rounding_gap (ha : 1 ≤ a) (ht : a ≤ τ) (ht' : τ ≤ T')
    (hp : ∀ i, 2*T'*|p i-p' i| ≤ Real.sqrt a) :
    (mileage g (project g (rounded p τ) - project g (rounded p' τ)):ℝ) ≤ d₀*(3*ρ) := by
  have ht₀ : 0 ≤ τ := by linarith only [ht,ha]
  apply (miles_project g _ _).trans
  apply le_trans _ (show ∑ _ : I, 3*ρ = d₀*(3*ρ) by rw [sum_const,card_univ,nsmul_eq_mul]).le
  apply sum_le_sum
  intro i _
  have he : |2*τ*p i-2*τ*p' i| ≤ ρ := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 2))
      (abs_nonneg _)).trans ((hp i).trans (Real.sqrt_le_sqrt ht))
  have h₁ : 1 ≤ ρ := Real.sqrt_one.ge.trans (Real.sqrt_le_sqrt (ha.trans ht))
  unfold rounded
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he,h₁,Int.floor_le (2*τ*p i),Int.floor_le (2*τ*p' i),
    Int.lt_floor_add_one (2*τ*p i),Int.lt_floor_add_one (2*τ*p' i)]

theorem shade_shift (ha : 1 ≤ a) (ht : a ≤ τ) (ht' : τ ≤ T')
    (hp : ∀ i, 2*T'*|p i-p' i| ≤ Real.sqrt a)
    (hx : (mileage g (x-y):ℝ) ≤ d₀*Real.sqrt a) :
    shade g p τ x ≤ C₁ * shade g p' τ y := by
  have hs : 0 < τ := by linarith only [ht,ha]
  have hi : 0 < ρ := by positivity
  let i := project g (rounded p τ)
  let j := project g (rounded p' τ)
  have he : (mileage g (y-j):ℝ) ≤ (mileage g (x-i):ℝ) + 4*d₀*ρ := by
    have h₁ := miles_triangle g y x j
    rw [miles_comm g y x] at h₁
    have h₂ := miles_triangle g x i j
    have hh := (Nat.cast_le (α := ℝ)).mpr (h₁.trans (Nat.add_le_add_left h₂ _))
    simp only [Nat.cast_add] at hh
    have h₃ : (mileage g (i-j):ℝ) ≤ d₀*(3*ρ) := rounding_gap g ha ht ht' hp
    linarith only [hh,hx,h₃,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]
  rw [shade,shade,mul_left_comm C₁,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hh := (div_le_div_of_nonneg_right he hi.le)
  rw [add_div,mul_div_cancel_right₀ _ hi.ne'] at hh
  dsimp only [i,j] at hh
  linarith only [hh]

end AH.Census.Group.Heat.Motion
