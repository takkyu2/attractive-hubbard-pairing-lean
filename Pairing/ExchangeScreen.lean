module

public import Pairing.BandScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform screening after the microscopic clock parameters are tied to the exchange scale -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter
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

variable {B : Finset (Label m X)}

theorem exceptional_cost (hI : Fintype.card I ≤ 3)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hy : 1024 ≤ Y)
    (hd : Simple δ) (hc : 1 ≤ β*scale t U/(side m:ℝ)) (i₀ : I) :
    ∀ᶠ N in Filter.atTop, ∀ (n k j : ℕ), N = side n → side n = j+j → side n = side m*k → 0 < k →
      Cloud (shadow (n := n) g t U μ β Y i₀ m k) (probMass δ t U μ β i₀)
        (4*Z δ t U μ β) (fun p => toll Y (span (length g) p)) :=
  shadow_law g i₀ hd hI ht hU hμ hβ hy (many_steps ht hU hy hI) (time_log ht hU hy hc)

include he hk

set_option maxHeartbeats 600000 in
theorem union_price (hI : Fintype.card I ≤ 3)
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hy : 1024 ≤ Y) (hU : 0 < U)
    (hw : 1 ≤ β*scale t U/(side m:ℝ)) (he₀ : β*scale t U/(side m:ℝ) ≤ Y)
    (hd₀ : 300 ≤ a) {r : ℕ} (hgap : GapScales (dt (side n)*(β*U/2)) Y L r)
    (hT : (occupiedSteps T).card ≤ L) (hT' : (occupiedSteps T').card ≤ L)
    (hh : Tiled (finePins I T) Λ A) (hh' : Tiled (finePins I T') Λ₂ A')
    (hp : deep δ T r₁ c₁ L a χ) (hp' : deep δ T' r₂ c₂ L a χ)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂)
    (hg : shielded δ t U μ β T A L i) (hg' : shielded δ t U μ β T' A' L i)
    (hd : sameClock T T') (he' : changesIn I T T' χ)
    (ha : (pulled Λ A M₀).det ≠ 0) (ha' : (pulled Λ₂ A' M₂).det ≠ 0)
    (hb : perimeter m k M₀ r₁ c₁ ⊆ B) (hB : B.Nonempty)
    (hobs : ∀ z ∈ B, ¬hidden g (shadow g t U μ β Y i m k T) z) :
    (M₂).det ≠ 0 ∧
    |Real.log ((M₂).det^2/(M₀).det^2) -
      Real.log ((pulled Λ₂ A' M₂).det^2/(pulled Λ A M₀).det^2)| ≤
      (B.card:ℝ)/Y^800 := by
  have hm : 0 < (side m:ℝ) := by unfold side; positivity
  obtain ⟨hs,hm',_⟩ := paid t β (m := m) hd₀ hy (by positivity) (exchange_cost ht hU hβ he₀)
  have hh₁ := screened_union g he hk hI ht hβ hμ (by linarith : 256 ≤ Y)
    (band_room ht hU hy hw he hk hgap) hT hT' hh hh' hp hp' hr hc hg hg' hd he' ha ha' hb hB hobs hs
  refine ⟨hh₁.1,hh₁.2.1.trans ?_⟩
  rw [Fintype.card_coe,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg B.card)).trans_eq (by ring)

end AH.Sweep.Beacon
