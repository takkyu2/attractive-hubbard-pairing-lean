module

public import Pairing.Labeled
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Screening for a union of any number of edits in the physical spacetime matrix -/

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

def defectLimit (t β : ℝ) (m : ℕ) := 2 + 7*(β*t/(side m:ℝ))
def allowance (t β b : ℝ) (m a : ℕ) := leak b a * defectLimit t β m * 131072

def affordable (t β b : ℝ) (m a : ℕ) :=
  2*(allowance t β b m a * expense t β b m * 131072^2) ≤ 1

variable {B : Finset (Label m X)}

include he hk

set_option maxHeartbeats 600000 in
theorem screened_union (hI : Fintype.card I ≤ 3)
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hy : 256 ≤ Y)
    (hL : 8*L+1 ≤ k) (hT : (occupiedSteps T).card ≤ L) (hT' : (occupiedSteps T').card ≤ L)
    (hh : Tiled (finePins I T) Λ A) (hh' : Tiled (finePins I T') Λ₂ A')
    (hp : deep δ T r₁ c₁ L a χ) (hp' : deep δ T' r₂ c₂ L a χ)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂)
    (hg : shielded δ t U μ β T A L i) (hg' : shielded δ t U μ β T' A' L i)
    (hd : sameClock T T') (he' : changesIn I T T' χ)
    (ha : (pulled Λ A M₀).det ≠ 0) (ha' : (pulled Λ₂ A' M₂).det ≠ 0)
    (hb : perimeter m k M₀ r₁ c₁ ⊆ B) (hB : B.Nonempty)
    (hobs : ∀ z ∈ B, ¬hidden g (shadow g t U μ β Y i m k T) z)
    (hs : affordable t β Y m a) :
    Comparison M₀ M₂ r₁ c₁ r₂ c₂
      (fun z : B => edgeMeasure (tail δ) t β k T z.val)
      (fun z : B => edgeMeasure (head δ) t β k T z.val)
      (Matrix.submatrix P₀ Subtype.val Subtype.val) (allowance t β Y m a) (expense t β Y m) 131072 := by
  obtain ⟨z,hz⟩ := hB
  have hv := (visible g (hobs z hz)).1
  have hd' := he'.affected hd δ t U μ β i
  have hf := wall_cover hh hh' hp hp' hr hc fence_binary (hd.same_lines δ t U μ β) hd'
  obtain ⟨h₁,h₂⟩ := surface_tags he hk hh ht hβ hμ hb
  have h₃ := physical_locality g he hk hy hL hT hT' hh hh' hp hp' hc hg hg' hd'
  have h₄ := defect_cost he hk hd' ht hβ hμ hI
  have hy₀ : 0 < Y := by linarith
  have hm : 0 < (side m:ℝ) := by unfold side; positivity
  refine hf.compare_all ha ha' hv.1 (torus_profile g hI (by linarith : 1 ≤ Y))
    Subtype.val_injective (fun z => (edgeMeasure_contact ht hβ _ _).nn)
    (fun z => (edgeMeasure_contact ht hβ _ _).nn) h₁ h₂ h₃ h₄
    (by unfold leak; positivity) (by change 0 ≤ 2 + 7*(β*t/(side m:ℝ)); positivity) (by unfold expense; positivity) ?_ hs
  intro x y
  exact hv.2 _ _ (.inl (visible g (hobs x.val x.property)).2) _ _ (.inr rfl) (.inl rfl)

end AH.Sweep.Beacon
