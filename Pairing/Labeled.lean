module

public import Pairing.SlicedDecay
public import Pairing.ShadowLaw

/-! # Assign each crossing in either direction to its actual exterior site and band -/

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

variable {B : Finset (Label m X)}

def perimeter {κ : Type} [Fintype κ] (m k : ℕ)
    (M : SqR (Point X I (side n))) (r c : κ → Point X I (side n)) :=
  (univ.filter fun u => exposure M r c u ≠ 0 ∨ exposure Mᵀ c r u ≠ 0).image
    (labelAt (X := X) (I := I) (n := n) m k)

omit [AddCommGroup X] in
theorem edgeMeasure_gate (t β : ℝ) (f : Index X I → X)
    {x : Fin (side n)} (j : Index X I) (hx : T x = none)
    (hz : x ∈ band n k z.1) (hg : f j = z.2) :
    edgeMeasure f t β k T z (gateSlot x j,f j) = dt (side n)*(β*t) :=
  ite_eq_left (show ∃ l v, v ∈ band n k z.1 ∧ T v = none ∧
    (gateSlot x j,f j) = (gateSlot v l,f l) ∧ f l = z.2 from ⟨j,x,hz,hx,rfl,hg⟩)

include he hk

omit [LinearOrder σ] in
theorem surface_tags (hh : Tiled (finePins I T) Λ A) (ht : 0 < t) (hβ : 0 < β)
    (hμ : |μ+U/2| ≤ t) (hb : perimeter m k M₀ r₁ c₁ ⊆ B) :
    Tagged M₀ r₁ c₁ π₀ (Subtype.val : B → Label m X)
      (fun z => edgeMeasure (tail δ) t β k T z.val) ∧
    Tagged M₀ᵀ c₁ r₁ π₀ (Subtype.val : B → Label m X)
      (fun z => edgeMeasure (head δ) t β k T z.val) := by
  constructor
  · intro u hu
    have h : π₀ u ∈ B := hb (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,.inl hu⟩,rfl⟩)
    refine ⟨⟨_,h⟩,rfl,?_⟩
    obtain ⟨hb,x,j,_,hx,rfl,_⟩ := left_gate hh ht hβ hμ hu
    exact hb.trans_eq (edgeMeasure_gate (z := π₀ (gateSlot x j,tail δ j)) t β (tail δ) j hx
      (band_in he hk x ((order X I).symm j).castSucc) rfl).symm
  intro u hu
  have h : π₀ u ∈ B := hb (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,.inr hu⟩,rfl⟩)
  refine ⟨⟨_,h⟩,rfl,?_⟩
  obtain ⟨hb,x,j,_,hx,rfl,_⟩ := right_gate hh ht hβ hμ hu
  exact hb.trans_eq (edgeMeasure_gate (z := π₀ (gateSlot x j,head δ j)) t β (head δ) j hx
      (band_in he hk x ((order X I).symm j).castSucc) rfl).symm

end AH.Sweep.Beacon
