module

public import Pairing.LooseBill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Nonvanishing and price for partial placements at a lit boundary -/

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

variable {W : SqR (Point X I (side n))}

variable {d : Label m X → Label m X → ℕ} {B : Finset (Label m X)}
  {p : Bool → Label m X} {ν : ℝ} {D h : ℕ}
local notation "dₚ" => Veil.route (length g) p
local notation "d₀" => Fintype.card I
open Census

variable {κ : Type} [Fintype κ] {f q : κ → Point X I (side n)}
  {s : ℝ}

variable {K M : ℕ} {H : ℝ} {R : Finset (Coord n)}
local notation "E₀" => innerError d₀ K M H Y (dt (side n) * (β*U/2))

open Filter
private theorem restore {a b c d x y z : ℝ}
    (he : |a-b-d| ≤ x) (hf : |c-a-y| ≤ z) :
    |(c-b)-(d+y)| ≤ x+z := by
  rw [abs_le] at he hf ⊢
  constructor <;> linarith

include he hk

set_option maxHeartbeats 1100000 in
theorem loose_force {j : κ → τ}
    (hI : Fintype.card I ≤ 3) (hsim : Simple δ) (ht : 0 < t) (hu : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν)
    (hy : 1024 ≤ Y) (hb : 256 ≤ b) (hyb : b^16 = Y)
    (hw : 1 ≤ β*scale t U/(side m:ℝ)) (hw' : β*scale t U/(side m:ℝ) ≤ Y)
    (hgap : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hT : (occupiedSteps T).card ≤ L) (hm : (M₀).det ≠ 0)
    (hh : Tiled (finePins I T) Λ A) (hh' : Tiled (finePins I T') Λ₂ A')
    (hp : Insulated dₚ S k r₁ c₁)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂)
    (hd : sameClock T T') (he' : changesIn I T T' χ)
    (hper : perimeter m k M₀ r₁ c₁ ⊆ B)
    (hobs : ∀ z ∈ B, LitAt δ t β b Y k dₚ T M₀ z)
    (hi : isolated δ T A) (hi' : isolated δ T' A')
    (hl : ∀ z, (foot I T (A z)).card ≤ 4*L) (hl' : ∀ z, (foot I T' (A' z)).card ≤ 4*L)
    (hq : ∀ z, Clock.Piece.regular (Y^51) (pieces Λ A z))
    (gs : Vacancies A' Λ₂ j f q)
    (gq : ∀ z ∉ Set.range j, Clock.Piece.regular (Y^51) (pieces Λ₂ A' z))
    (hx : ∀ z, χ (f z) = 0) (hz : ∀ z, χ (q z) = 0)
    (hR : (spread I T' A' univ).card ≤ M*R.card)
    (hS : duration R (β*scale t U) ≤ H)
    (hK : (univ.filter fun z => (pieces Λ₂ A' z).charged).card ≤ K) :
    (Clock.force M₂ f q).det ≠ 0 ∧
    |Real.log (Clock.force M₂ f q).det - (quoteCost δ t U μ β T' A' j + exteriorLog M₀ r₁ c₁)| ≤
      E₀ + ((B.card:ℝ)/Y^800)/2 := by
  have hdeg : 48*degree d₀ ≤ Y := by
    have hI' : (d₀ : ℝ) ≤ 3 := by exact_mod_cast hI
    unfold degree
    linarith
  apply Clock.eventual_leading (gs.rows hh')
  filter_upwards [steep_eventually dₚ b] with s hs
  have hG := loose_gallery g he hk hI hsim ht hu hβ hn hv hμ hy hb hyb hw hw' hgap hT hm hh hh'
    hp hr hc hd he' hper hobs hi hi' hl hl' hq gs gq hx hz hs
  obtain ⟨hf,hf'⟩ := hG.fee
  exact ⟨hf, restore
    (loose_bill gs hh' hsim hi' ht hu hβ hn hv hμ hdeg hgap hl' gq hs.1 hR hS hK (i := i)) hf'⟩

end AH.Sweep.Beacon
