module

public import Pairing.TurnPanel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Bridge lower and upper bounds with movement tests, exclusions and reserved bins -/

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

local notation "b₃" => opposite d
local notation "m₁" => (mirror z₀ v δ y)
variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}
local notation "r₀" => bothEnds z₀ v δ d u a R

local notation "T₀" => ticket g A d u a p
local notation "T₁" => ticket g A b₃ u a p
local notation "Y₀" => (∑ j, T₀ (z₀ j) (v j))
local notation "Y₁" => (∑ j, T₁ (m₁ j) (v j))

variable {ξ : I → ℤ}
local notation "y₀" => project g ξ
local notation "α₀" => floorMass I
local notation "K₀" => tubeMass I D
local notation "P₀" => speed ξ Θ
local notation "p₂" => (fun _ : Dir I => (1:ℝ))
local notation "r₂" => (fun w => testedWalk A d u S w ∧ r₀ w)
local notation "D₃" => (training I A + (training I A + 2*d₀*elapsed u S))

structure Diffuses (u : B → ℝ) (L : ℕ) (ξ : I → ℤ) (σ H D : ℝ) : Prop where
  size : 1 ≤ σ
  period : σ ≤ L
  lower : 2*σ^2 ≤ ∑ b, u b
  upper : ∑ b, u b ≤ 4*σ^2
  slow : D ≤ slowness I * σ
  reach : ∀ i, |(ξ i:ℝ)| ≤ D*σ
  mesh : Motion.mesh I u ≤ floorMass I/(4*σ^Fintype.card I)
  tube : leak I H ≤ floorMass I/8
  room : 2*(H*σ) ≤ L
  short : ∀ b, u b ≤ (∑ c, u c)/4

def corridor (δ : I → X) (A : Gauge) (d : B → ℕ) (u : B → ℝ) (a R : ℝ)
    (S : Finset B) (ξ : I → ℤ) (W : ℝ) (w : Word B I) :=
  (tube (cuts d) (speed ξ (∑ b, u b)) ξ u W w ∧
     testedWalk A d u S w ∧ bothEnds z₀ v δ d u a R w)

local notation "𝓟₀" => corridor z₀ v δ A d u a R S ξ (H*σ)
local notation "𝒵" => restricted p₂ u (fun w => 𝓟₀ w ∧ dest δ w = y₀)

variable (s : Stem u p L a R q (σ/2)) (r' : Diffuses u L ξ σ H D)
include s r'

omit [Fintype J] in
theorem corridor_upper : 𝒵 ≤ (8/σ)^d₁ := by
  have hs := zero_lt_one.trans_le r'.size
  apply le_trans _ (upper g (r := p₂) (q := 1) (fun _ => le_rfl) zero_le_one s.nonneg
    (fun b => by rw [mul_one]; exact s.fine b)
    hs r'.period (by rw [mul_one]; linarith only [r'.lower,sq_nonneg σ]) y₀)
  exact restricted_le (r := p₂) (P' := fun w => dest δ w = y₀)
    (fun _ => zero_le_one) s.nonneg (fun _ h => h.2)

variable [Nonempty I]
theorem corridor_lower (t : permitted u p L A) (hd : Function.Injective d)
    (f : Feasible u p A) (hp : p = P₀) (hy : y = y₀)
    (hf : Audience g z₀ v A d u a R) (hb : Audience g m₁ v A b₃ u a R)
    (he : Y₀ ≤ E) (he' : Y₁ ≤ E)
    (hcost : D₃ + exclusion I A a R q (σ/2) E ≤ α₀/8/σ^d₁) :
    K₀/σ^d₁ ≤ 𝒵 := by
  have h := penalty.both (W := r₂) s.drift s.nonneg
    (tests_cost s.drift s.nonneg s.step hd f S)
    (avoid_price g z₀ v s t hd hf hb he he') (fun _ _ => And.intro)
  unfold penalty at h
  rw [hp,hy] at h
  have hs := zero_lt_one.trans_le r'.size
  have hj := cuts_join hd (lt_of_lt_of_le (by positivity) r'.lower) r'.short
  have h₁ := ordinary_tube g s.nonneg s.fine r'.size r'.period r'.lower r'.upper
    (cuts_ordered d) hj r'.slow r'.reach r'.mesh r'.tube r'.room (h.trans hcost)
  simpa only [corridor,not_not] using h₁

end AH.Census.Group.Heat.Motion
