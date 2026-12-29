module

public import Pairing.BlendFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Volume independent two sided estimates for the ordinary and broken kernels -/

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

local notation "Γ₇" => regime I m σ
local notation "w₇" => runway I m σ
local notation "a₇" => (w₇)^2
local notation "R₇" => ((m:ℝ)^2 * w₇)

local notation "k₈" => gapRadius I m σ
local notation "v₈" => loadScale I m σ
local notation "l₈" => ⌊σ⌋₊

variable {C J' : Type} [Fintype C] [Fintype J']
    (z' : J' → X) (v' : J' → Word C I) {d' : C → ℕ} {u' : C → ℝ}
    {P' : X → X → Word C I → Prop} {b' c'' e f : X} {W : Finset X}
local notation "P₆" => admit z₀ v δ Γ₇ d u a₇ R₇ σ H D
local notation "P₇" => admit z' v' δ Γ₇ d' u' a₇ R₇ σ H D
local notation "f₆" => arrival z₀ v δ
local notation "F₆" => leg δ u P
local notation "F₇" => leg δ u' P'

variable {N : ℕ} {ε : ℝ} [Nonempty I] [Fintype X]
local notation "b₉" => (8:ℝ)^d₁
local notation "σ₀" => σ^d₁
local notation "a₉" => tubeMass I D
local notation "K₈" => leg δ u P₆
local notation "K₉" => leg δ u' P₇

variable (s : Roomy I k m σ D H ε c) (h : Fits I m N k σ D H ε η)
    (s₁ : IntervalCheck L d u σ H η)
    (s₂ : IntervalCheck L d' u' σ H η)
include s h s₁ s₂

variable (t : Samples g z₀ v d u m N σ Z b c')
    (t' : Samples g z' v' d' u' m N σ Z b' c'')
    (hz : D*σ ≤ Z+1) (hx : inBox g Z (b-x)) (hy : inBox g Z (c''-y))
    (hi : away g z₀ (gapRadius I m σ) x)
    (hj : away g (arrival z' v' δ) (gapRadius I m σ) y)
include t t' hz hx hy hi hj

omit s in
theorem broken_estimate
    (he : inBox g Z (c'-e)) (hf : inBox g Z (b'-f))
    (hxe : inBox g (D*σ) (e-x)) (hfy : inBox g (D*σ) (y-f))
    (hi' : away g f₆ k₈ e) (hj' : away g z' k₈ f) :
    (a₉)^2/(σ₀)^2 ≤ broken K₈ K₉ x y e f ∧
    broken K₈ K₉ x y e f ≤ (b₉)^2/(σ₀)^2 := by
  have hr := open_pair g z₀ v z' v' (h.schedule s₁) (h.schedule s₂)
    (Fits.enough g z₀ v h t) (Fits.enough g z' v' h t') gap_ge hz hx hy he hf
    hxe hfy hi hj hi' hj'
  simpa only [div_pow] using hr

theorem joined_estimate
    (hl : 2*l₈ < L) (hc : inBox g (Z-l₈) (c'-z)) (hb : inBox g (Z-l₈) (b'-z))
    (hxz : inBox g (D*σ-l₈) (z-x)) (hzy : inBox g (D*σ-l₈) (y-z))
    (hw : (W.card:ℝ) ≤ c*v₈) (he : ∀ j, f₆ j ∈ W) (hf : ∀ j, z' j ∈ W)
    (hp : ∀ w ∉ taboo g k₈ W, ∀ r, P₆ x w r → P x w r)
    (hp' : ∀ w ∉ taboo g k₈ W, ∀ r, P₇ w y r → P' w y r) :
    (a₉)^2/2/σ₀ ≤ joined F₆ F₇ x y ∧ joined F₆ F₇ x y ≤ b₉/σ₀ := by
  obtain ⟨hl₀,hu₀⟩ := closed_pair g z₀ v z' v' (h.schedule s₁) (h.schedule s₂)
    (Fits.enough g z₀ v h t) (Fits.enough g z' v' h t') gap_ge hz hx hy hc hb
    hxz hzy hi hj he hf hp hp'
  rw [div_pow] at hu₀
  refine ⟨le_trans ?_ hl₀,hu₀⟩
  have hs := pow_pos s.broad.window.positive d₁
  apply le_trans _ (mul_le_mul_of_nonneg_right (Roomy.midpoints g (z := z) s hw hl)
    (sq_nonneg _))
  apply le_of_eq
  field_simp

end AH.Census.Group.Heat.Motion
