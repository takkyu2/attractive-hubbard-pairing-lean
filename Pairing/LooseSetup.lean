module

public import Pairing.LooseReady
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All probe and determinant estimates for a tiled change with arbitrary complementary cuts -/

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
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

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
local notation "F₂" => Clock.raisedLinks M₂ f q s

include he hk

set_option maxHeartbeats 1050000 in
theorem loose_gallery {j : κ → τ}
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
    (hs : Steep dₚ b s) :
    Gallery δ t β b Y k dₚ T M₀ F₂ r₁ c₁ r₂ c₂ χ B := by
  have hL := band_room ht hu hy hw he hk hgap
  have hd' : 48*degree d₀ ≤ Y := by
    have hI' : (d₀ : ℝ) ≤ 3 := by exact_mod_cast hI
    unfold degree
    linarith
  obtain ⟨hr₀,_,_,hμ'⟩ := small_parameters ht hu (dilate_spec ht hu) hn hv hd'
  rw [← hμ] at hμ'
  have hμ₀ := (le_mul_of_one_le_right (abs_nonneg _) hr₀).trans hμ'
  have hd₀ : ∀ x y, dₚ x y ≤ length g x y := Veil.direct p _
  have hg := port_geometry p (geometry g)
  have hb₀ : 1 ≤ b := by linarith
  have eq : occupiedSteps T = occupiedSteps T' := by
    ext z
    simp only [occupiedSteps,mem_filter,ne_eq,hd.empty]
  obtain ⟨ha,hg₀⟩ := ordinary_ready g hg hd₀ hh hsim hi ht hu hβ hn hv hμ hd' hgap hl hq
    hL hT hb₀ hyb.le (i := i)
  obtain ⟨ha',hg₁⟩ := loose_ready g hg hd₀ gs hh' hsim hi' ht hu hβ hn hv hμ hd' hgap hl' gq
    hL (eq ▸ hT) hb₀ ((pow_le_pow_right₀ hb₀ (by decide : 4 ≤ 16)).trans hyb.le) hs (i := i)
  exact physical_gallery g he hk hI ht hβ hμ₀ hy hb hyb.ge (exchange_cost ht hu hβ hw')
    hL hT hm (masked_links hx hz s) hh hh' hp hr hc hg₀ hg₁ hd he' ha ha' hper hobs

end AH.Sweep.Beacon
