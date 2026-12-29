module

public import Pairing.CurrentJunction
public import Pairing.CurrentScore
public import Pairing.PanelCurrent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Current comparison for unions with a visible boundary -/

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

local notation "D₁" => tangent δ i M₀
local notation "D₂" => tangent δ i M₂
local notation "H₀" => expense t β Y m

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {j h : κ → Point X I (side n)} {B : Finset (Label m X)}

local notation "a₀" => (β*t/(side m:ℝ))
local notation "σ₀" => allowance t β Y m a

variable {D p : ℝ}
local notation "C₀" => accessCost X a₀ H₀ D
local notation "C₁" => visitPrice l C₀ H₀
local notation "C₂" => (σ₀+2*internalRate l Y p)
local notation "C₃" => Flux.tripleCost (C₂*((Finset.card B:ℝ)^2*C₁))

theorem strong_scale (ht : 0 < t) (hU : 0 < U) (hy : 1024 ≤ Y) : scale t U ≤ t := by
  have hy' : 1 ≤ Y := by linarith
  have h : 2 ≤ Y^100 := by
    refine le_trans ?_ (pow_le_pow_right₀ hy' (by decide : 1 ≤ 100))
    rw [pow_one]
    linarith
  rw [dilate_spec ht hU,le_div_iff₀ ht] at h
  rw [scale,div_le_iff₀ hU]
  nlinarith only [mul_le_mul_of_nonneg_right h ht.le]

include he hk

set_option maxHeartbeats 1300000 in
theorem union_probes
    (hI : Fintype.card I ≤ 3)
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hy : 1024 ≤ Y) (hU : 0 < U)
    (hw : 1 ≤ β*scale t U/(side m:ℝ))
    {r : ℕ} (hgap : GapScales (dt (side n)*(β*U/2)) Y L r)
    (hT : (occupiedSteps T).card ≤ L) (hT' : (occupiedSteps T').card ≤ L)
    (hh : Tiled (finePins I T) Λ A) (hh' : Tiled (finePins I T') Λ₂ A')
    (hp : deep δ T r₁ c₁ L a χ) (hp' : deep δ T' r₂ c₂ L a χ)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂)
    (hg : shielded δ t U μ β T A L i) (hg' : shielded δ t U μ β T' A' L i)
    (hd : sameClock T T') (he' : changesIn I T T' χ)
    (ha : (pulled Λ A M₀).det ≠ 0) (ha' : (pulled Λ₂ A' M₂).det ≠ 0)
    (hb : perimeter m k M₀ r₁ c₁ ⊆ B) (hM : (M₂).det ≠ 0)
    {A₉ : ℝ} {valid₀ : Label m X → Prop} (hb₇ : 8 ≤ b) (hle : b ≤ Y)
    (hv : InverseBound g t U μ β b i k T A₉ valid₀)
    (hobs : ∀ z ∈ B, valid₀ z) (hs : 2*(σ₀*A₉*131072^2) ≤ 1)
    (hsim : Simple δ) (hD : 1 ≤ D) (hsp : ∀ z ∈ B, Spaced k D z.1 T)
    (hu : Patch.volume (pulled Λ A Λ) ≤ p)
    (hu' : Patch.volume (pulled Λ₂ A' Λ₂) ≤ p) :
    |Flux.observe M₂ D₂ - Flux.observe M₀ D₁ -
      (Flux.observe (pulled Λ₂ A' M₂) (pulled Λ₂ A' D₂) -
       Flux.observe (pulled Λ A M₀) (pulled Λ A D₁))| * saving l ≤ Flux.tripleCost (C₂*((Finset.card B:ℝ)^2 *
         visitPrice l (accessCost X a₀ A₉ D) A₉)) := by
  have hm : 0 < (side m:ℝ) := by unfold side; positivity
  have hL := band_room ht hU hy hw he hk hgap
  have hy' : 256 ≤ Y := by linarith
  have hd' := he'.affected hd δ t U μ β i
  have hf := wall_cover hh hh' hp hp' hr hc fence_binary (hd.same_lines δ t U μ β) hd'
  obtain ⟨h₁,h₂⟩ := surface_tags he hk hh ht hβ hμ hb
  have h₃ := physical_locality g he hk hy' hL hT hT' hh hh' hp hp' hc hg hg' hd'
  have h₄ := defect_cost he hk hd' ht hβ hμ hI
  obtain ⟨d,hj⟩ := complete hf.ri
  obtain ⟨w,hw'⟩ := complete hf.ci
  have hj₁ : Chart r₁ (d ∘ Sum.inr) := ⟨d,hj,fun _ => rfl⟩
  have hw₁ : Chart c₁ (w ∘ Sum.inr) := ⟨w,hw',fun _ => rfl⟩
  have h₅ := hf.local_load ha ha' (torus_profile g hI (by linarith : 1 ≤ Y))
    (fun _ => (edgeMeasure_contact ht hβ _ _).nn)
    (fun _ => (edgeMeasure_contact ht hβ _ _).nn)
    h₁ h₂ h₃ h₄ (by unfold leak; positivity) (by positivity) hj₁ hw₁
  have hw₀ := hw.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (strong_scale ht hU hy) hβ.le) hm.le)
  exact compare_currents g he hk hI hsim ht hβ hμ hy hD hw₀ hb₇ hle hv
    hobs hsp hM hh hf ha ha' hg hg' hu hu' hb hs hj₁ hw₁ h₅

set_option maxHeartbeats 1300000 in
theorem union_current
    (hI : Fintype.card I ≤ 3)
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
    (hobs : ∀ z ∈ B, ¬hidden g (shadow g t U μ β Y i m k T) z)
    (hsim : Simple δ) (hD : 1 ≤ D) (hsp : ∀ z ∈ B, Spaced k D z.1 T)
    (hu : Patch.volume (pulled Λ A Λ) ≤ p)
    (hu' : Patch.volume (pulled Λ₂ A' Λ₂) ≤ p) :
    (M₂).det ≠ 0 ∧
    |Flux.observe M₂ D₂ - Flux.observe M₀ D₁ -
      (Flux.observe (pulled Λ₂ A' M₂) (pulled Λ₂ A' D₂) -
       Flux.observe (pulled Λ A M₀) (pulled Λ A D₁))| * saving l ≤ C₃ := by
  have hm : 0 < (side m:ℝ) := by unfold side; positivity
  obtain ⟨hs,_,_⟩ := paid t β (m := m) hd₀ hy (by positivity) (exchange_cost ht hU hβ he₀)
  have hL := band_room ht hU hy hw he hk hgap
  have hy' : 256 ≤ Y := by linarith
  have hM := (screened_union g he hk hI ht hβ hμ hy' hL hT hT' hh hh' hp hp' hr hc hg hg'
    hd he' ha ha' hb hB hobs hs).1
  obtain ⟨z,hz⟩ := hB
  have hv := (visible g (hobs z hz)).1
  exact ⟨hM,union_probes g he hk hI ht hβ hμ hy hU hw hgap hT hT' hh hh' hp hp' hr hc
    hg hg' hd he' ha ha' hb hM (by linarith) le_rfl (hv.asBound g)
    (fun u hu => (visible g (hobs u hu)).2) hs hsim hD hsp hu hu'⟩

end AH.Sweep.Beacon
