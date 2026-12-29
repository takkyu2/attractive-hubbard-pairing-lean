module

public import Pairing.TripCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform loss of an arbitrary path event forced to meet prescribed partners -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

variable {Γ : Trip X B C I → Type} [∀ t, Fintype (Γ t)]
    {W : (Σ t, Γ t) → ℝ} {t : Trip X B C I}

variable [NeZero L] (g : Spectral.Grid δ L) [Nonempty I]
    (h : Fits I m N k σ D H ε η)
    (s₁ : IntervalCheck L d u σ H η)
    (s₂ : IntervalCheck L d' u' σ H η)
local notation "b₈" => (8:ℝ)^Fintype.card I
local notation "σ₀" => σ^Fintype.card I
include g h s₁ s₂

variable (s₀ : Roomy I k m σ D H ε c)
    [Fintype J] [Fintype J']
    (z₀ : J → X) (v : J → Word B I) (z' : J' → X) (v' : J' → Word C I)
    {U : Finset X}
local notation "k₈" => gapRadius I m σ
local notation "v₈" => loadScale I m σ
local notation "f₆" => arrival z₀ v δ

variable (hv : ∀ j, preparedBoth (regime I m σ) d u ((runway I m σ)^2)
      ((m:ℝ)^2*runway I m σ) (v j))
    (hv' : ∀ j, preparedBoth (regime I m σ) d' u' ((runway I m σ)^2)
      ((m:ℝ)^2*runway I m σ) (v' j))
    (hn : Fintype.card J ≤ k) (hn' : Fintype.card J' ≤ k)
    (hi : away g z₀ (gapRadius I m σ) x) (hj : away g (arrival z' v' δ) (gapRadius I m σ) y)
    {F : (Σ t, Γ t) → Prop} [DecidablePred F]
    (hnn : ∀ v, 0 ≤ W v) (he : ∀ z, F z → W z ≠ 0 →
      ¬ok (respect z₀ v δ d) (respect z' v' δ d') x y z.1)
include s₀ hv hv' hn hn' hi hj hnn he

theorem contact_closed (hu : ∀ t, subtotal W t ≤ pay δ u u' P P' x y p none t)
    (hw : (U.card:ℝ) ≤ c*v₈) (h₁ : ∀ j, f₆ j ∈ U) (h₂ : ∀ j, z' j ∈ U) :
    (∑ v, if F v then W v else 0) ≤ ε*((b₈)^2+2)/σ₀ :=
  (omitted hnn hu he).trans
    (joined_defect g z₀ v z' v' s₀ h s₁ s₂ hv hv' hn hn' hi hj hw h₁ h₂)

theorem contact_open {z : Bool}
    (hu : ∀ t, subtotal W t ≤ pay δ u u' P P' x y p (some z) t)
    (h₁ : away g f₆ k₈ (p z)) (h₂ : away g z' k₈ (p (!z))) :
    (∑ v, if F v then W v else 0) ≤ 2*ε*b₈/(σ₀)^2 :=
  (omitted hnn hu he).trans
    (broken_defect g z₀ v z' v' s₀ h s₁ s₂ hv hv' hn hn' hi hj h₁ h₂)

end Passage
end AH.Census.Group.Heat.Motion
