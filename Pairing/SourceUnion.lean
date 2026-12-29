module

public import Pairing.SourceLocale
public import Pairing.ExchangeScreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A common exterior comparison for distributed sources -/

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

local notation "P₂" => envelope (length (m := m) g) b
variable {W : SqR (Point X I (side n))}

variable {B : Finset (Label m X)}

include he hk

set_option maxHeartbeats 900000 in
theorem source_union (hI : Fintype.card I ≤ 3)
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hbb : 256 ≤ b) (hy : b ≤ Y)
    (hL : 8*L+1 ≤ k) (hT : (occupiedSteps T).card ≤ L) (hm' : masked χ M₂ W)
    (hh : Tiled (finePins I T) Λ A) (hh' : Tiled (finePins I T') Λ₂ A')
    (hp : deep δ T r₁ c₁ L a χ) (hp' : deep δ T' r₂ c₂ L a χ)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂)
    (hg : shielded δ t U μ β T A L i) (hg' : Damped δ t U μ β T' A' W L a χ)
    (hW : Transmits g b m k t U μ β T' A' W)
    (hd : sameClock T T') (he' : changesIn I T T' χ)
    (ha : (pulled Λ A M₀).det ≠ 0) (ha' : (pulled Λ₂ A' W).det ≠ 0)
    (hb : perimeter m k M₀ r₁ c₁ ⊆ B) (hB : B.Nonempty)
    (hobs : ∀ z ∈ B, ¬hidden g (shadow g t U μ β Y i m k T) z)
    (hs : affordable t β Y m a) :
    Comparison M₀ W r₁ c₁ r₂ c₂
      (fun z : B => edgeMeasure (tail δ) t β k T z.val)
      (fun z : B => edgeMeasure (head δ) t β k T z.val)
      (Matrix.submatrix P₂ Subtype.val Subtype.val) (allowance t β Y m a) (expense t β Y m) 131072 := by
  obtain ⟨z,hz⟩ := hB
  have hv := (visible g (hobs z hz)).1
  have hd' := he'.affected hd δ t U μ β i
  have hf := wall_cover hh hh' hp hp' hr hc fence_binary (hd.same_lines δ t U μ β) hd'
  obtain ⟨h₁,h₂⟩ := surface_tags he hk hh ht hβ hμ hb
  have h₃ := insert_locality g he hk hbb hy hL hT hh hh' hp hm' hc hg hg' hW hd'
  have h₄ : ∀ z, rowBill (wall M₀ W χ) π₀ z ≤ defectLimit t β m := by
    rw [hidden_wall hm']
    exact defect_cost he hk hd' ht hβ hμ hI
  have hy₀ : 0 < Y := by linarith
  have hm : 0 < (side m:ℝ) := by unfold side; positivity
  refine (covered_edit hf hp hm').compare_all ha ha' hv.1 (torus_profile g hI (by linarith : 1 ≤ b))
    Subtype.val_injective (fun z => (edgeMeasure_contact ht hβ _ _).nn)
    (fun z => (edgeMeasure_contact ht hβ _ _).nn) h₁ h₂ h₃ h₄
    (by unfold leak; positivity) (by change 0 ≤ 2 + 7*(β*t/(side m:ℝ)); positivity) (by unfold expense; positivity) ?_ hs
  intro x y
  exact (hv.2 _ _ (.inl (visible g (hobs x.val x.property)).2) _ _ (.inr rfl) (.inl rfl)).trans
    (mul_le_mul_of_nonneg_left (rate_weaken (by linarith) hy _) (by unfold expense; positivity))

end AH.Sweep.Beacon
