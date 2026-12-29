module

public import Pairing.TurnStart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Combining endpoint-restricted estimates for a complete avoidance condition -/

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
local notation "d₁" => Fintype.card I

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)
local notation "κ₀" => clash z₀ v δ

local notation "b₂" => watch d u a
local notation "b₃" => opposite d
local notation "p₁" => drift p
local notation "u₂" => (fun w => hit b₂ (encounter κ₀ δ) w)
local notation "m₁" => (mirror z₀ v δ y)
variable {D E F G : ℝ}

def penalty (δ : I → X) (u : B → ℝ) (p : I → ℝ) (y : X)
    (P : Word B I → Prop) (F : ℝ) :=
  restricted (drift p) u (fun w => ¬P w ∧ dest δ w = y) ≤ F

variable {P Q W : Word B I → Prop}
local notation "B₀" => penalty δ u p y

theorem penalty.raw (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (h : restricted p₁ u (fun w => ¬P w) ≤ F) : B₀ P F :=
  le_trans (restricted_le (drift_nn hp) hu (fun _ h => h.1)) h

theorem penalty.both (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (h : B₀ P F) (h' : B₀ Q G)
    (he : ∀ w, dest δ w = y → P w → Q w → W w) : B₀ W (F+G) := by
  unfold penalty at h h' ⊢
  apply le_trans _ (add_le_add h h')
  apply union_pair (drift_nn hp) hu
  rintro w ⟨hn,hy⟩
  by_cases hw : P w
  · exact .inr ⟨fun hq => hn (he _ hy hw hq),hy⟩
  exact .inl ⟨hw,hy⟩

theorem penalty.map (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (h : B₀ P F) (he : ∀ w, dest δ w = y → P w → W w) : B₀ W F :=
  le_trans (restricted_le (drift_nn hp) hu
    (fun w h => ⟨fun h' => h.1 (he w h.2 h'),h.2⟩)) h

def checkedHalf (δ : I → X) (d : B → ℕ) (u : B → ℝ) (a R : ℝ) (w : Word B I) :=
  gentle d u a R w ∧ misses z₀ v δ d u w

def bothEnds (δ : I → X) (d : B → ℕ) (u : B → ℝ) (a R : ℝ) (w : Word B I) :=
  gentle d u a R w ∧ gentle (opposite d) u a R w ∧ evades z₀ v δ d w

omit [Fintype J] in
theorem half_cost (hp : ∀ i, |p i| ≤ 1/2) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (hs : 0 < σ) (hL : σ ≤ L)
    (he : 2*σ^2 ≤ Θ-a) (hp' : ∀ i, 2*a*|p i| ≤ R)
    (hz : spacedStart g z₀ v d u a R)
    (h : restricted p₁ u (fun w => u₂ w ∧ dest δ w = y) ≤ F) :
    B₀ (checkedHalf z₀ v δ d u a R) (tail I a q R * (8/σ)^d₁ + F) := by
  have hh : B₀ (fun w => ¬u₂ w) F := by simpa only [penalty,not_not] using h
  exact penalty.both (P := gentle d u a R) hp hu (gentle_tail g hp hq hq' hu hl hs hL he hp' y) hh
    fun _ _ h₁ h₂ => ⟨h₁,misses_of_watch g z₀ v hz h₁ h₂⟩

omit [Fintype J] in
theorem ends_cost (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (h : B₀ (checkedHalf z₀ v δ d u a R) F)
    (h' : B₀ (checkedHalf m₁ v δ b₃ u a R) G) :
    B₀ (bothEnds z₀ v δ d u a R) (F+G) :=
  penalty.both hp hu h h' fun _ hy hf hb =>
    ⟨hf.1,hb.1,evades_of_halves z₀ v hy hf.2 hb.2⟩

end AH.Census.Group.Heat.Motion
