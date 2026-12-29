module

public import Pairing.NetBox
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One finite family of tests for all starts, velocities, and remaining subfamilies -/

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

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {p' : I → ℝ} {T' τ : ℝ} {ξ ξ' : I → ℤ}
local notation "C₁" => Real.exp (4*d₀)

variable {k l : ℕ}

def priced (A : Gauge) (d : B → ℕ) (u : B → ℝ) (a : ℝ) (k l : ℕ) (E : ℝ) :=
  ∀ j : Nodes I k × Nodes I k, ∑ i, ticket g A d u a
    (speed (approx l j.2) (∑ b, u b)) (z₀ i + project g (approx l j.1)) (v i) ≤ E

def cheap (A : Gauge) (d : B → ℕ) (u : B → ℝ) (a D E : ℝ) :=
  ∀ ξ ξ' : I → ℤ, (∀ i, |(ξ i:ℝ)| ≤ D) → (∀ i, |(ξ' i:ℝ)| ≤ D) →
    ∑ i, ticket g A d u a (speed ξ' (∑ b, u b)) (z₀ i+project g ξ) (v i) ≤ E

theorem priced.uniform (ha : 1 ≤ a) (hu : ∀ b, 0 ≤ u b) (ht : 0 < Θ)
    (hl : 0 < l) (hl' : (l:ℝ) ≤ Real.sqrt a) (hk : D ≤ (k:ℝ)*l)
    (he : priced g z₀ v A d u a k l E) :
    cheap g z₀ v A d u a D (C₁*E) := by
  intro ξ ξ' hx hv
  obtain ⟨i,hi⟩ := position_net g hl hl' (fun j => (hx j).trans hk)
  obtain ⟨i',hi'⟩ := speed_net hl hl' ht (fun j => (hv j).trans hk)
  exact (collective_shift g z₀ v ha hu hi' hi).trans (mul_le_mul_of_nonneg_left (he (i,i'))
    (Real.exp_pos _).le)

omit [NeZero L] in
theorem cheap.restrict {J' : Type} [Fintype J'] (hu : ∀ b, 0 ≤ u b) (e : J' ↪ J)
    (he : cheap g z₀ v A d u a D E) : cheap g (z₀ ∘ e) (v ∘ e) A d u a D E := by
  intro ξ ξ' hx hv
  let f := fun i => ticket g A d u a (speed ξ' Θ) (z₀ i+project g ξ) (v i)
  have h : ∑ j, f (e j) = ∑ i ∈ univ.image e, f i := (sum_image e.injective.injOn).symm
  exact h.le.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ticket_nn g hu)).trans
    (he ξ ξ' hx hv))

end AH.Census.Group.Heat.Motion
