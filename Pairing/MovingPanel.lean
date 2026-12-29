module

public import Pairing.InternalBill
public import Pairing.UnionJunction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A local condition on the marked clock which pays for all current estimates -/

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

local notation "P" => pieces Λ A
local notation "q" => Panel.charge I t β (spread I T A univ)
local notation "d₀" => Fintype.card I
variable {ν : ℝ} {r : ℕ}

structure Moving (δ : I → X) (t U μ β : ℝ) (T : Record X (side n))
    (A : σ → Clock.Placed (Depth (side n) (width X I)) X) (L : ℕ) (p : ℝ) : Prop where
  tiled : Tiled (finePins I T) (lines δ t U μ β T) A
  apart : isolated δ T A
  short : ∀ s, (foot I T (A s)).card ≤ 4*L
  ready : ∀ s, Clock.Piece.regular (dilate t U^51) (pieces (lines δ t U μ β T) A s)
  unit : ∀ s, (pieces (lines δ t U μ β T) A s).volume ≤ 1
  cap : Panel.charge I t β (spread I T A univ) +
    ((univ.filter (fun s => (pieces (lines δ t U μ β T) A s).charged)).card:ℝ) ≤ p

structure Counted (g : Grid δ (side l)) (t U μ β : ℝ) (T : Record X (side n))
    (A : σ → Clock.Placed (Depth (side n) (width X I)) X) (L : ℕ) (i : I) (p : ℝ) : Prop where
  invertible : (pulled (lines δ t U μ β T) A (spacetime δ t U μ β i T)).det ≠ 0
  decay : shielded δ t U μ β T A L i
  bill : Patch.volume (pulled (lines δ t U μ β T) A (lines δ t U μ β T)) ≤ p
  flow : |Flux.observe (pulled (lines δ t U μ β T) A (spacetime δ t U μ β i T))
    (pulled (lines δ t U μ β T) A (tangent δ i (spacetime δ t U μ β i T))) -
    signedMoves δ i A| * saving l ≤ errorBound l (2*dilate t U^163) p

set_option maxHeartbeats 900000 in
theorem Moving.counted (i : I)
    (hh : Moving δ t U μ β T A L p) (hs : Simple δ)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L r) :
    Counted g t U μ β T A L i p := by
  obtain ⟨ho,hc⟩ := residuals hh.tiled hs hh.apart ht hU hβ hn hv hμ hd hg
    hh.short (fun _ => hh.ready)
  have h₁ : 0 ≤ q := le_trans (sum_nonneg fun _ _ => Flux.bill_nn _ _) hc
  have h₂ : q ≤ p := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hh.cap
  have hp := h₁.trans h₂
  have hy := hg.wide
  refine ⟨?_,localization hh.tiled hs hh.apart ht hU hβ hn hv hμ hd hg hh.short
    (fun _ => hh.ready) i, (volume_sum hh.ready hh.unit).trans ((add_le_add hc le_rfl).trans hh.cap),?_⟩
  · have he := (scale_decay g hh.tiled hd hh.short ho 1 ⟨zero_le_one,le_rfl⟩).1
    rw [one_smul] at he
    rw [split_spacetime,hh.tiled.total]
    exact he
  refine (internal_current g i hh.tiled hs hh.apart ht hU hβ hn hv hμ hd hg hh.short
    (fun _ => hh.ready)).trans ?_
  unfold errorBound
  gcongr

end AH.Sweep.Beacon
