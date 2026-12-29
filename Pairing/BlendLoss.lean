module

public import Pairing.BlendFloor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Relative scale of all additional contacts for a fixed finite number of partners -/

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
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ}
local notation "d₁" => Fintype.card I

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}

variable {b c' : X} {Z : ℝ}

variable {P Q : X → X → Word B I → Prop}
variable {k l : ℕ} {η : ℝ}

local notation "w₇" => runway I m σ
local notation "R₇" => ((m:ℝ)^2 * w₇)

local notation "k₈" => gapRadius I m σ
local notation "v₈" => loadScale I m σ

variable {C J' : Type} [Fintype C] [Fintype J']
    (z' : J' → X) (v' : J' → Word C I) {d' : C → ℕ} {u' : C → ℝ}
    {P' : X → X → Word C I → Prop} {b' c'' e f : X} {W : Finset X}
local notation "f₆" => arrival z₀ v δ
local notation "F₆" => leg δ u P
local notation "F₇" => leg δ u' P'
local notation "E₆" => leg δ u (trimLeg P (respect z₀ v δ d))
local notation "E₇" => leg δ u' (trimLeg P' (respect z' v' δ d'))

variable {N : ℕ} {ε : ℝ} [Nonempty I] [Fintype X]
local notation "b₉" => (8:ℝ)^d₁
local notation "u₉" => (8/σ)^d₁
local notation "σ₀" => σ^d₁

variable (s : Roomy I k m σ D H ε c) (h : Fits I m N k σ D H ε η)
    (s₁ : IntervalCheck L d u σ H η)
    (s₂ : IntervalCheck L d' u' σ H η)
include s h s₁ s₂

variable (hv : ∀ j, preparedBoth (regime I m σ) d u ((runway I m σ)^2)
      ((m:ℝ)^2*runway I m σ) (v j))
    (hv' : ∀ j, preparedBoth (regime I m σ) d' u' ((runway I m σ)^2)
      ((m:ℝ)^2*runway I m σ) (v' j))
    (hn : Fintype.card J ≤ k) (hn' : Fintype.card J' ≤ k)
    (hi : away g z₀ (gapRadius I m σ) x)
    (hj : away g (arrival z' v' δ) (gapRadius I m σ) y)
include hv hv' hn hn' hi hj

theorem broken_defect (he : away g f₆ k₈ e) (hf : away g z' k₈ f) :
    broken F₆ F₇ x y e f - broken E₆ E₇ x y e f ≤ 2*ε*b₉/(σ₀)^2 := by
  have hs := s.broad.window.positive
  apply (open_loss g z₀ v z' v' (h.schedule s₁) (h.schedule s₂)
    hv hv' gap_ge hi hj he hf).trans
  apply (mul_le_mul_of_nonneg_right
    (add_le_add (h.paid s₁ hn) (h.paid s₂ hn')) (by positivity : 0 ≤ u₉)).trans_eq
  rw [div_pow]
  field_simp
  ring

theorem joined_defect (hw : (W.card:ℝ) ≤ c*v₈)
    (he : ∀ j, f₆ j ∈ W) (hf : ∀ j, z' j ∈ W) :
    joined F₆ F₇ x y - joined E₆ E₇ x y ≤ ε*((b₉)^2+2)/σ₀ := by
  have hh := Roomy.defect s hw
  rw [pow_mul] at hh
  apply (closed_loss g z₀ v z' v' (h.schedule s₁) (h.schedule s₂)
    hv hv' gap_ge hi hj he hf).trans
  exact (add_le_add hh (add_le_add (h.paid s₁ hn) (h.paid s₂ hn'))).trans_eq (by ring)

end AH.Census.Group.Heat.Motion
