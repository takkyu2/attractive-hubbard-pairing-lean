module

public import Pairing.EndsWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Single-edit log cost for a partially filled feasible placement -/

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

open Wick.Clock
variable {C D' : Ends (Point X I (side n))} {s : ℝ}
local notation "C₀" => Ends.sub C r₁
local notation "C₂" => Ends.sub D' r₂

variable {K M : ℕ} {H : ℝ} {R : Finset (Coord n)}
local notation "E₀" => innerError d₀ K M H Y (dt (side n) * (β*U/2))

open Filter
include he hk
set_option maxHeartbeats 1600000 in
theorem local_price {j : (C₀).idx → σ} {j' : (C₂).idx → τ}
    (hI : Fintype.card I ≤ 3) (hsim : Simple δ) (ht : 0 < t) (hu : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν)
    (hy : 1024 ≤ Y) (hb : 256 ≤ b) (hyb : b^16 = Y)
    (hw : 1 ≤ β*scale t U/(side m:ℝ)) (hw' : β*scale t U/(side m:ℝ) ≤ Y)
    (hgap : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hT : (occupiedSteps T).card ≤ L) (hm : C.valid M₀) (hm' : D'.valid M₂)
    (hlink : Ends.Tied C D' r₁ c₁ χ)
    (hh : Tiled (finePins I T) Λ A) (hh' : Tiled (finePins I T') Λ₂ A')
    (hp : Insulated dₚ S k r₁ c₁)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂)
    (hd : sameClock T T') (he' : changesIn I T T' χ)
    (hper : perimeter m k M₀ r₁ c₁ ⊆ B)
    (hobs : ∀ᶠ a in atTop, ∀ z ∈ B, Readable δ t β b Y k dₚ T (C.put M₀ a) z)
    (hi : isolated δ T A) (hi' : isolated δ T' A')
    (hl : ∀ z, (foot I T (A z)).card ≤ 4*L) (hl' : ∀ z, (foot I T' (A' z)).card ≤ 4*L)
    (gs : Vacancies A Λ j (C₀).row (C₀).col)
    (hq : ∀ z ∉ Set.range j, Clock.Piece.regular (Y^51) (pieces Λ A z))
    (gs' : Vacancies A' Λ₂ j' (C₂).row (C₂).col)
    (gq : ∀ z ∉ Set.range j', Clock.Piece.regular (Y^51) (pieces Λ₂ A' z))
    (hR : (spread I T A univ).card ≤ M*R.card)
    (hR' : (spread I T' A' univ).card ≤ M*R.card)
    (hS : duration R (β*scale t U) ≤ H)
    (hK : (univ.filter fun z => (pieces Λ A z).charged).card ≤ K)
    (hK' : (univ.filter fun z => (pieces Λ₂ A' z).charged).card ≤ K) :
    |(Real.log (D'.value M₂) - Real.log (C.value M₀)) -
      2*(quoteCost δ t U μ β T' A' j' - quoteCost δ t U μ β T A j)| ≤
      2*(E₀+E₀+((B.card:ℝ)/Y^800)/2) := by
  have hd' : 48*degree d₀ ≤ Y := by
    have hI' : (d₀ : ℝ) ≤ 3 := by exact_mod_cast hI
    unfold degree
    linarith
  have hd₀ : ∀ x y, dₚ x y ≤ length g x y := Veil.direct p _
  have hp' := hp.depth g hd₀ (band_room ht hu hy hw he hk hgap) hT
  obtain ⟨a,ha,ha'⟩ := hlink.count hr (fun _ hu => (hp'.inside _ hu).1)
  refine end_single (t := t) (β := β) (δ := δ) (b := b) (k := k) (d := dₚ) (T := T) («χ» := χ)
    (u := r₁) (v := c₁) (u' := r₂) (v' := c₂) (S := B) hm hm' ha ha' ?_
  filter_upwards [hobs,Ends.eventually_regular hm,steep_eventually dₚ b] with s ho hm₀ hs
  have h₀ := ends_lookout g he hk hI hsim ht hu hβ hn hv hμ hy hb hyb hw hw' hgap hT hm₀ hlink
    hh hh' hp hr hc hd he' hper ho hi hi' hl hl' gs hq gs' gq hs
  exact ⟨h₀,interior_toll hlink.before gs hh hsim hi ht hu hβ hn hv hμ hd' hgap hl hq hs.1 hR
    hS hK (i := i),interior_toll hlink.after gs' hh' hsim hi' ht hu hβ hn hv hμ hd' hgap hl'
    gq hs.1 hR' hS hK' (i := i)⟩

end AH.Sweep.Beacon
