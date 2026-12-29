module

public import Pairing.FanBall
import Mathlib.Tactic.Linarith

/-! # Total mass, smoothing and loss for one directed leg -/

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
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}
local notation "d₁" => Fintype.card I

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}
local notation "p₂" => (fun _ : Dir I => (1:ℝ))

variable {b c' : X} {Z : ℝ}

variable {P Q : X → X → Word B I → Prop}
local notation "free₁" => massAt δ p₂ u
local notation "price₀" => (8/σ)^d₁
variable {k l : ℕ} {η : ℝ}

def leg (δ : I → X) (u : B → ℝ) (P : X → X → Word B I → Prop) (x y : X) :=
  restricted p₂ u (fun w => P x y w ∧ dest δ w = y-x)

def trimLeg (P Q : X → X → Word B I → Prop) (x y : X) (w : Word B I) :=
  P x y w ∧ Q x y w

local notation "leg₀" => leg δ u

theorem leg_nn (hu : ∀ b, 0 ≤ u b) : 0 ≤ leg₀ P x y :=
  restricted_nn (fun _ => zero_le_one) hu _

theorem leg_le (hu : ∀ b, 0 ≤ u b) : leg₀ P x y ≤ free₁ (y-x) :=
  restricted_le (r := p₂) (P := fun w => P x y w ∧ dest δ w = y-x)
    (P' := fun w => dest δ w = y-x) (fun _ => zero_le_one) hu fun _ h => h.2

theorem leg_loss (hu : ∀ b, 0 ≤ u b) :
    leg₀ P x y - leg₀ (trimLeg P Q) x y ≤
      restricted p₂ u (fun w => ¬Q x y w ∧ dest δ w = y-x) := by
  rw [leg,leg,restricted,restricted,restricted,← sum_sub_distrib]
  apply sum_le_sum
  intro w _
  have hh := law_nn (r := p₂) (fun _ => zero_le_one) hu w
  by_cases h : P x y w <;> by_cases h' : Q x y w <;>
    by_cases he : dest δ w = y-x <;> simp [trimLeg,h,h',he,hh]

theorem leg_upper (s : Stem u p L a R q (σ/2)) (f : Diffuses u L ξ σ H D)
    (g : Spectral.Grid δ L) : leg₀ P x y ≤ price₀ := by
  apply (leg_le s.nonneg).trans
  exact upper g (r := p₂) (q := 1) (fun _ => le_rfl) zero_le_one s.nonneg
    (fun b => by rw [mul_one]; exact s.fine b)
    (zero_lt_one.trans_le f.size) f.period
    (by rw [mul_one]; linarith only [f.lower,sq_nonneg σ]) _

variable [Fintype X]

theorem mass_total (hu : ∀ b, 0 ≤ u b) (e : X ≃ X) :
    ∑ z, free₁ (e z) ≤ 1 := by
  rw [Equiv.sum_comp e (free₁)]
  unfold massAt
  rw [sum_comm]
  simpa using law_le (r := p₂) (fun _ => zero_le_one) hu

theorem leg_left (hu : ∀ b, 0 ≤ u b) (x : X) : ∑ z, leg₀ P x z ≤ 1 :=
  le_trans (sum_le_sum fun _ _ => leg_le hu) (mass_total hu (Equiv.subRight x))

theorem leg_right (hu : ∀ b, 0 ≤ u b) (y : X) : ∑ z, leg₀ P z y ≤ 1 :=
  le_trans (sum_le_sum fun _ _ => leg_le hu) (mass_total hu (Equiv.subLeft y))

end AH.Census.Group.Heat.Motion
