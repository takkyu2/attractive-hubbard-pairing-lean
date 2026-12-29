module

public import Pairing.NetShade
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The net comparison for either type of contact test and an arbitrary background -/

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
local notation "d₀" => (Fintype.card I : ℝ)
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}
local notation "t₀" => timed d u
local notation "s₀" => (fun b => before d (d b))

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {p' : I → ℝ} {T' τ : ℝ} {ξ ξ' : I → ℤ}
local notation "C₁" => Real.exp (4*d₀)

local notation "w₁" => (fun b => walked δ (s₀ b) w)

theorem fee_shift (ha : 1 ≤ a) (hu : ∀ b, 0 ≤ u b)
    (hp : ∀ i, 2*Θ*|p i-p' i| ≤ Real.sqrt a)
    (hx : (mileage g (x-y):ℝ) ≤ d₀*Real.sqrt a)
    (f : B → ℝ) (hf : ∀ b, 0 ≤ f b) (ht : ∀ b, 0 < f b → a ≤ t₀ b) :
    ∑ b, f b * shade g p (t₀ b) (x+w₁ b) ≤
      C₁ * ∑ b, f b * shade g p' (t₀ b) (y+w₁ b) := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro b _
  rcases (hf b).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul,mul_zero]
  rw [mul_left_comm C₁]
  exact mul_le_mul_of_nonneg_left (shade_shift g ha (ht b he) (elapsed_le hu _) hp
    (by rw [add_sub_add_right_eq_sub]; exact hx)) he.le

theorem ticket_shift (ha : 1 ≤ a) (hu : ∀ b, 0 ≤ u b)
    (hp : ∀ i, 2*Θ*|p i-p' i| ≤ Real.sqrt a)
    (hx : (mileage g (x-y):ℝ) ≤ d₀*Real.sqrt a) :
    ticket g A d u a p x w ≤ C₁ * ticket g A d u a p' y w := by
  unfold ticket
  split
  · exact fee_shift g ha hu hp hx (due d u a) (due_nn hu _ _)
      (fun b hb => by unfold due at hb; split at hb; assumption; exact (lt_irrefl _ hb).elim)
  unfold listed
  split
  · exact fee_shift g ha hu hp hx (visitFee d u a w) (fun _ => visitFee_nn _)
      (fun b hb => by unfold visitFee at hb; split at hb; assumption; exact (lt_irrefl _ hb).elim)
  rw [mul_zero]

theorem collective_shift (ha : 1 ≤ a) (hu : ∀ b, 0 ≤ u b)
    (hp : ∀ i, 2*Θ*|p i-p' i| ≤ Real.sqrt a)
    (hx : (mileage g (x-y):ℝ) ≤ d₀*Real.sqrt a) :
    ∑ j, ticket g A d u a p (z₀ j+x) (v j) ≤
      C₁ * ∑ j, ticket g A d u a p' (z₀ j+y) (v j) := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  exact ticket_shift g ha hu hp (by rw [add_sub_add_left_eq_sub]; exact hx)

end AH.Census.Group.Heat.Motion
