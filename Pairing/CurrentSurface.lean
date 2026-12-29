module

public import Pairing.RateVisit
public import Pairing.PairedRate
public import Pairing.ExchangeScreen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! # The cost on an arbitrary common exterior of two records -/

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
variable {A₉ : ℝ} {valid₀ : Label m X → Prop}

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

variable {D p : ℝ}
local notation "C₀" => accessCost X a₀ A₉ D
local notation "C₁" => visitPrice l C₀ A₉
local notation "C₂" => (σ₀+2*internalRate l Y p)
local notation "C₃" => Flux.tripleCost (C₂*((Finset.card B:ℝ)^2*C₁))

theorem visit_nn :
    Controls Q₂ Q₂ := by
  have hh := (Γ).lift_nn Prod.snd Prod.snd (M₀)⁻¹
  exact (hh.mul ((Controls.reflect (A := (Λ).map abs) (fun _ _ => abs_nonneg _)).inflate
    (by positivity : 0 ≤ 14*(side l:ℝ)))).mul hh

theorem visit_pays (hd : Simple δ) (hm : (M₀).det ≠ 0) (z : X) :
    (Γ).Pays Prod.snd ((Γ).atCut z Prod.snd Prod.snd (M₀)⁻¹ (Flux.rateInv M₀ D₁)) Q₂ z := by
  have hh : (Γ).Pays Prod.snd ((Γ).atCut z Prod.snd Prod.snd M₀ D₁)
      ((14*(side l:ℝ)) • (Λ).map abs) z := part_rate g i hd z T t U μ β id id
  exact Flux.Gauge.cut_inv hm hh ((Γ).lift_nn _ _ _)

include he hk

omit [DecidableEq κ] in
set_option maxHeartbeats 600000 in
theorem visit_surface (hI : Fintype.card I ≤ 3)
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hy : 8 ≤ b)
    (hd : 1 ≤ D) (hw : 1 ≤ a₀)
    (hv : InverseBound g t U μ β b i k T A₉ valid₀)
    (hobs : ∀ z ∈ B, valid₀ z)
    (hsp : ∀ z ∈ B, Spaced k D z.1 T)
    (hj : Function.Injective j) (hh : Function.Injective h) :
    0 ≤ tension ℓ ρ ((Q₀ + Q₂).submatrix h j) ∧
    tension ℓ ρ ((Q₀ + Q₂).submatrix h j) ≤ (B.card:ℝ)^2 * C₁ := by
  have hq := ((Γ).lift_nn Prod.snd Prod.snd (M₀)⁻¹).add (visit_nn g (i := i) (T := T) (t := t) (U := U) (μ := μ) (β := β))
  have hl (x : B) := (edgeMeasure_contact (R := T) (k := k) ht hβ (tail δ) x.val).nn
  have hr (x : B) := (edgeMeasure_contact (R := T) (k := k) ht hβ (head δ) x.val).nn
  constructor
  · exact sum_nonneg fun u _ => mul_nonneg (sum_nonneg fun x _ => hl x (j u))
      (sum_nonneg fun v _ => mul_nonneg (sum_nonneg fun x _ => hr x (h v)) (hq.pos _ _))
  rw [← Fintype.card_coe B]
  refine total_tension (L := L₀) (R := R₀) fun x y => ?_
  exact (tension_restrict hj hh hq (hl y) (hr x)).trans
    (two_visits g ht hβ hμ hI he hk hy hd hw hv (hobs x x.property) (hsp y y.property)
      (hobs y y.property))

end AH.Sweep.Beacon
