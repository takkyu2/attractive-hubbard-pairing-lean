module

public import Pairing.FanMeet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Lower bound with full hard nearest-neighbour exclusion at all cuts -/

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
local notation "d₁" => Fintype.card I

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

local notation "b₃" => opposite d
variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}
local notation "y₀" => project g ξ
local notation "α₀" => floorMass I
local notation "K₀" => tubeMass I D
local notation "p₂" => (fun _ : Dir I => (1:ℝ))
local notation "D₃" => (training I A + (training I A + 2*d₀*elapsed u S))

variable {b c' : X} {Z : ℝ}
local notation "Δ₀" => (Option (Dir I))
local notation "f₁" => (fun j => z₀ j - x)
local notation "z₁" => (expand f₁ δ)
local notation "v₁" => (shadowWord v)
local notation "g₁" => (fun j => z₀ j - b)
local notation "g₂" => (fun j => c' - z₀ j - dest δ (v j))
local notation "r₁" => (4*d₀*R+1)
local notation "n₀" => (Fintype.card Δ₀:ℝ)

def solo (A : Gauge) (d : B → ℕ) (u : B → ℝ) (a R σ H D : ℝ) (w : Word B I) :=
  preparedBoth A d u a R w ∧
  (∀ i, |(rise w i:ℝ)| ≤ D*σ) ∧
  tube (cuts d) (speed (rise w) (∑ b, u b)) (rise w) u (H*σ) w

def safe (δ : I → X) (d : B → ℕ) (S : Finset B) (x : X) (w : Word B I) :=
  off z₀ v δ d x w ∧ reserved S w

def journey (δ : I → X) (A : Gauge) (d : B → ℕ) (u : B → ℝ) (a R σ H D : ℝ)
    (S : Finset B) (x : X) (w : Word B I) :=
  solo A d u a R σ H D w ∧ safe z₀ v δ d S x w

local notation "B₁" => journey z₀ v δ A d u a R σ H D S x
local notation "Z₃" => restricted p₂ u (fun w => B₁ w ∧ dest δ w = y-x)
local notation "c₁" => cheap g g₁ v A d u a (Z+1)
local notation "c₂" => cheap g g₂ v A b₃ u a (Z+1)
local notation "δ₃" => exclusion I A a R q (σ/2) (n₀*E)

omit [Fintype I] [Fintype J] in
theorem journey_of_corridor (hξ : ∀ i, |(ξ i:ℝ)| ≤ D*σ)
    (hw : corridor z₁ v₁ δ A d u a R S ξ (H*σ) w) : B₁ w := by
  obtain ⟨ht,⟨h₁,h₂,hr⟩,hg,hg',he⟩ := hw
  refine ⟨⟨⟨⟨h₁,hg⟩,h₂,hg'⟩,?_,?_⟩,evades_off z₀ v he,hr⟩
  · rw [ht.1]; exact hξ
  rw [ht.1]; exact ht

structure Route (u : B → ℝ) (A : Gauge) (L : ℕ) (ξ : I → ℤ) (a R σ H D q : ℝ) : Prop where
  scale : Diffuses u L ξ σ H D
  stem : Stem u (speed ξ (∑ b, u b)) L a R q (σ/2)
  fee : permitted u (speed ξ (∑ b, u b)) L A
  feasible : Feasible u (speed ξ (∑ b, u b)) A

variable [Nonempty I]

theorem journey_lower (s : Route u A L ξ a R σ H D q)
    (hd : Function.Injective d) (hξ : y-x = y₀) (hdist : D*σ ≤ Z+1)
    (hx : inBox g Z (b-x)) (hy : inBox g Z (c'-y))
    (hi : ∀ j, r₁ < (mileage g (z₀ j-x):ℝ))
    (hj : ∀ j, r₁ < (mileage g (z₀ j+dest δ (v j)-y):ℝ))
    (hv : ∀ j, preparedBoth A d u a R (v j))
    (hf : c₁ E) (hb : c₂ E) (hcost : D₃ + δ₃ ≤ α₀/8/σ^d₁) :
    K₀/σ^d₁ ≤ Z₃ := by
  have hn i := (s.scale.reach i).trans hdist
  apply le_trans (corridor_lower g z₁ v₁ s.stem s.scale s.fee hd s.feasible rfl hξ
    (audience_out g z₀ v hv hi) (audience_in g z₀ v hv hj)
    (price_out g z₀ v hn hx hf) (price_in g z₀ v hn hy hb) hcost)
  exact restricted_le (fun _ => zero_le_one) s.stem.nonneg fun w hw =>
    ⟨journey_of_corridor z₀ v s.scale.reach hw.1,hw.2.trans hξ.symm⟩

end AH.Census.Group.Heat.Motion
