module

public import Pairing.WindingTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed moves from the accepted inverse test on two nonzero closed records -/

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

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "χ" => (fence (n := n) (I := I) S k)
local notation "M₂" => spacetime δ t U μ β i T'
local notation "Λ₂" => lines δ t U μ β T'
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "r₂" => origin Λ₂ A'
local notation "c₂" => position Λ₂ A'
local notation "Y" => dilate t U

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {j h : κ → Point X I (side n)} {B : Finset (Label m X)}

variable {D p : ℝ}

def recordedPrice (X : Type) [Fintype X] (l m a : ℕ) (t β b D p : ℝ) (w : ℕ) :=
  Flux.tripleCost ((allowance t β b m a + 2*internalRate l b p) *
    ((w:ℝ)^2 * visitPrice l (accessCost X (β*t/(side m:ℝ)) (8*boosted t β b m*b) D)
      (8*boosted t β b m*b))) + 2*errorBound l (2*b^163) p

include he hk

set_option maxHeartbeats 1000000 in
theorem winding_lit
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
    (hb : perimeter m k M₀ r₁ c₁ ⊆ B)
    (hm : (M₀).det ≠ 0) (hm' : (M₂).det ≠ 0) (hb₇ : 256 ≤ b) (hle : b ≤ Y)
    {v : Bool → Label m X} (hv₀ : length g (v true) (v false) ≤ 2) (hyb : b^16 = Y)
    (hobs : ∀ z ∈ B, LitAt δ t β b Y k (Veil.route (length g) v) T M₀ z)
    (hsim : Simple δ) (hD : 1 ≤ D) (hsp : ∀ z ∈ B, Spaced k D z.1 T) :
    |β * (score δ t U μ β i T' - score δ t U μ β i T) -
      (signedMoves δ i A' - signedMoves δ i A)| * saving l ≤
      recordedPrice X l m a t β Y D p B.card := by
  have hd' : 48*degree (Fintype.card I) ≤ Y := by
    have hi : (Fintype.card I:ℝ) ≤ 3 := by exact_mod_cast hI
    unfold degree; linarith
  obtain ⟨h₁,_,_,h₂⟩ := small_parameters ht hU (dilate_spec ht hU) hn hv hd'
  rw [← hμ] at h₂
  have ht' := (le_mul_of_one_le_right (abs_nonneg _) h₁).trans h₂
  have h₃ := hh.counted g i hsim ht hU hβ hn hv hμ hd' hgap
  have h₄ := hh'.counted g i hsim ht hU hβ hn hv hμ hd' hgap
  have h₅ := union_probes g he hk hI ht hβ ht' hy hU hw hgap hT hT'
    hh.tiled hh'.tiled hp hp' hr hc h₃.decay h₄.decay hd he' h₃.invertible h₄.invertible
    hb hm' (by linarith : 8 ≤ b) hle (recorded_bound (k := k) g hm hb₇ hyb hv₀)
    hobs (recorded_budget ht hβ hU hy he₀ hd₀) hsim hD hsp h₃.bill h₄.bill
  rw [score_current i t U μ β hsim,score_current i t U μ β hsim,← mul_sub] at h₅
  exact cost_three (s := saving l) (by unfold saving; positivity) h₅ h₄.flow h₃.flow

end AH.Sweep.Beacon
