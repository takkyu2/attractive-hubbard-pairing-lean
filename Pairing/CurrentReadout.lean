module

public import Pairing.MovingPanel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The actual electronic score reads the signed displacement of the moving tiles -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "D₀" => Depth (side n) (width X I)
local notation "ℬ" => Clock.backbone (finePins I T)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "χ" => (fence (n := n) (I := I) S k)
local notation "M₂" => spacetime δ t U μ β i T'
local notation "W₁" => wall M₀ M₂ χ
local notation "Λ₂" => lines δ t U μ β T'
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "r₂" => origin Λ₂ A'
local notation "c₂" => position Λ₂ A'
local notation "Y" => dilate t U
local notation "P₀" => envelope (length (m := m) g) Y

local notation "Γ" => spatial g i
local notation "D₁" => tangent δ i M₀
local notation "D₂" => tangent δ i M₂
local notation "Q₀" => Flux.Gauge.lift Γ Prod.snd Prod.snd (M₀)⁻¹
local notation "Q₁" => Flux.Gauge.lift Γ Prod.snd Prod.snd
local notation "P₁" => envelope (length (m := m) g) (Y/2)
local notation "H₀" => expense t β Y m

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {j h : κ → Point X I (side n)} {B : Finset (Label m X)}
local notation "L₀" => leftAt δ t β k T j (Subtype.val : B → Label m X)
local notation "R₀" => rightAt δ t β k T h (Subtype.val : B → Label m X)

local notation "ℓ" => Flux.left L₀
local notation "ρ" => Flux.right R₀
local notation "K₀" => Flux.change M₀ M₂ r₁ c₁ r₂ c₂ j h
local notation "K₁" => Flux.changeRate M₀ D₁ M₂ D₂ r₁ c₁ r₂ c₂ j h
local notation "Q₂" => (Q₀ * ((14*(side l:ℝ)) • Matrix.map Λ abs) * Q₀)
local notation "a₀" => (β*t/(side m:ℝ))
local notation "σ₀" => allowance t β Y m a
local notation "δ₀" => (markers g t U μ β Y i m k T)

variable {D p : ℝ}
local notation "C₀" => accessCost X a₀ H₀ D
local notation "C₁" => visitPrice l C₀ H₀
local notation "C₂" => (σ₀+2*internalRate l Y p)
local notation "C₃" => Flux.tripleCost (C₂*((Finset.card B:ℝ)^2*C₁))

theorem cost_three {e f u v d s a : ℝ} (hs : 0 ≤ s)
    (h : |e-(u-v)| * s ≤ d) (h₁ : |u-f| * s ≤ a) {w : ℝ} (h₂ : |v-w| * s ≤ a) :
    |e-(f-w)| * s ≤ d+2*a := by
  have he : e-(f-w) = (e-(u-v))+((u-f)-(v-w)) := by ring
  rw [he,two_mul]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hs).trans ?_
  rw [add_mul]
  exact add_le_add h ((mul_le_mul_of_nonneg_right (abs_sub _ _) hs).trans
    (by rw [add_mul]; exact add_le_add h₁ h₂))

def scorePrice (X : Type) [Fintype X] (l m a : ℕ) (t β b D p : ℝ) (w : ℕ) :=
  Flux.tripleCost ((allowance t β b m a + 2*internalRate l b p) *
    ((w:ℝ)^2 * visitPrice l (accessCost X (β*t/(side m:ℝ)) (expense t β b m) D)
      (expense t β b m))) + 2*errorBound l (2*b^163) p

include he hk

set_option maxHeartbeats 1000000 in
theorem winding
    (hI : Fintype.card I ≤ 3)
    (ht : 0 < t) (hβ : 0 < β) {ν : ℝ} (hn : 0 ≤ ν) (hv : ν ≤ 1)
    (hμ : μ = chem (Fintype.card I) t U ν) (hy : 1024 ≤ Y) (hU : 0 < U)
    (hw : 1 ≤ β*scale t U/(side m:ℝ)) (he₀ : β*scale t U/(side m:ℝ) ≤ Y)
    (hd₀ : 300 ≤ a) {r : ℕ} (hgap : GapScales (dt (side n)*(β*U/2)) Y L r)
    (hT : (occupiedSteps T).card ≤ L) (hT' : (occupiedSteps T').card ≤ L)
    (hh : Moving δ t U μ β T A L p) (hh' : Moving δ t U μ β T' A' L p)
    (hp : deep δ T r₁ c₁ L a χ) (hp' : deep δ T' r₂ c₂ L a χ)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂)
    (hd : sameClock T T') (he' : changesIn I T T' χ)
    (hb : perimeter m k M₀ r₁ c₁ ⊆ B) (hB : B.Nonempty)
    (hobs : ∀ z ∈ B, ¬hidden g (shadow g t U μ β Y i m k T) z)
    (hsim : Simple δ) (hD : 1 ≤ D) (hsp : ∀ z ∈ B, Spaced k D z.1 T) :
    (M₂).det ≠ 0 ∧
    |β * (score δ t U μ β i T' - score δ t U μ β i T) -
      (signedMoves δ i A' - signedMoves δ i A)| * saving l ≤
      scorePrice X l m a t β Y D p B.card := by
  have hd' : 48*degree (Fintype.card I) ≤ Y := by
    have hi : (Fintype.card I:ℝ) ≤ 3 := by exact_mod_cast hI
    unfold degree; linarith
  obtain ⟨h₁,_,_,h₂⟩ := small_parameters ht hU (dilate_spec ht hU) hn hv hd'
  rw [← hμ] at h₂
  have ht' := (le_mul_of_one_le_right (abs_nonneg _) h₁).trans h₂
  have h₃ := hh.counted g i hsim ht hU hβ hn hv hμ hd' hgap
  have h₄ := hh'.counted g i hsim ht hU hβ hn hv hμ hd' hgap
  obtain ⟨hM,h₅⟩ := union_current g he hk hI ht hβ ht' hy hU hw he₀ hd₀ hgap hT hT'
    hh.tiled hh'.tiled hp hp' hr hc h₃.decay h₄.decay hd he' h₃.invertible h₄.invertible
    hb hB hobs hsim hD hsp h₃.bill h₄.bill
  rw [score_current i t U μ β hsim,score_current i t U μ β hsim,← mul_sub] at h₅
  exact ⟨hM,cost_three (s := saving l) (by unfold saving; positivity) h₅ h₄.flow h₃.flow⟩

end AH.Sweep.Beacon
