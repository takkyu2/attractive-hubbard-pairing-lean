module

public import Pairing.TripCap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Guaranteed microscopic weights from the background observation tests -/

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
local notation "σ₀" => σ^Fintype.card I
local notation "a₀" => tubeMass I D
include g h s₁ s₂

variable (s₀ : Roomy I k m σ D H ε c)
    [Fintype J] [Fintype J']
    (z₀ : J → X) (v : J → Word B I) (z' : J' → X) (v' : J' → Word C I)
    {U : Finset X}
local notation "Γ₇" => regime I m σ
local notation "w₇" => runway I m σ
local notation "a₇" => ((w₇)^2)
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "k₈" => gapRadius I m σ
local notation "v₈" => loadScale I m σ
local notation "l₈" => ⌊σ⌋₊
local notation "P₆" => admit z₀ v δ Γ₇ d u a₇ R₇ σ H D
local notation "P₇" => admit z' v' δ Γ₇ d' u' a₇ R₇ σ H D
local notation "f₆" => arrival z₀ v δ

variable {b c₀ b' c' z : X}
    (t₁ : Samples g z₀ v d u m N σ Z b c₀)
    (t₂ : Samples g z' v' d' u' m N σ Z b' c')
    (hz : D*σ ≤ Z+1) (hx : inBox g Z (b-x)) (hy : inBox g Z (c'-y))
    (hi : away g z₀ (gapRadius I m σ) x)
    (hj : away g (arrival z' v' δ) (gapRadius I m σ) y)
include t₁ t₂ hz hx hy hi hj

theorem floor_open {i : Bool}
    (he : inBox g Z (c₀-p i)) (hf : inBox g Z (b'-p (!i)))
    (hxe : inBox g (D*σ) (p i-x)) (hfy : inBox g (D*σ) (y-p (!i)))
    (hi' : away g f₆ k₈ (p i)) (hj' : away g z' k₈ (p (!i)))
    (hl : ∀ t, pay δ u u' P₆ P₇ x y p (some i) t ≤ subtotal W t) :
    (a₀)^2/(σ₀)^2 ≤ ∑ v, W v :=
  (broken_estimate g z₀ v z' v' h s₁ s₂ t₁ t₂ hz hx hy hi hj he hf hxe hfy hi' hj').1.trans
    (lower hl)

include s₀ in
theorem floor_closed
    (hs : 2*l₈ < L) (hc : inBox g (Z-l₈) (c₀-z)) (hb : inBox g (Z-l₈) (b'-z))
    (hxz : inBox g (D*σ-l₈) (z-x)) (hzy : inBox g (D*σ-l₈) (y-z))
    (hw : (U.card:ℝ) ≤ c*v₈) (he : ∀ j, f₆ j ∈ U) (hf : ∀ j, z' j ∈ U)
    (hp : ∀ w ∉ taboo g k₈ U, ∀ r, P₆ x w r → P x w r)
    (hp' : ∀ w ∉ taboo g k₈ U, ∀ r, P₇ w y r → P' w y r)
    (hl : ∀ t, pay δ u u' P P' x y p none t ≤ subtotal W t) :
    (a₀)^2/2/σ₀ ≤ ∑ v, W v :=
  (joined_estimate g z₀ v z' v' s₀ h s₁ s₂ t₁ t₂ hz hx hy hi hj hs hc hb
    hxz hzy hw he hf hp hp').1.trans (lower hl)

end Passage
end AH.Census.Group.Heat.Motion
