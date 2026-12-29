module

public import Pairing.PilePrice
public import Pairing.PileDepth
public import Pairing.PileSize

/-! # A local certificate for use in one joint electronic erasure -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.ArrayCore Wick.Clock.Strands Wick.Clock.Bundle Beacon Census.Group


variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ}

structure Ticket (δ : I → X) (t U μ β : ℝ) (i : I) (T : Record X (side n))
    (G : Spectral.Grid δ (side w)) (M K L a k D : ℕ) (R : Finset (Coord n))
    (S B : Finset (Label m X)) {σ κ : Type} [Fintype σ]
    (A : σ → Placed (Depth (side n) (width X I)) X) (E : Finset σ) (x y : κ → σ)
    (f h : κ → Point X I (side n)) : Prop where
  tiled : Tiled (finePins I T) (lines δ t U μ β T) A
  depth : deep δ T (origin (lines δ t U μ β T) A) (position (lines δ t U μ β T) A)
    L a (fence S k)
  rim : perimeter m k (spacetime δ t U μ β i T)
    (origin (lines δ t U μ β T) A) (position (lines δ t U μ β T) A) ⊆ B
  pos : B.Nonempty
  visible : ∀ z ∈ B, ¬hidden G (shadow G t U μ β (dilate t U) i m k T) z
  alone : isolated δ T A
  area : (spread I T A univ).card ≤ M * R.card
  tile : ∀ j, (foot I T (A j)).card ≤ 4*L
  count : (univ.filter fun j => (pieces (lines δ t U μ β T) A j).charged).card ≤ K
  regular : ∀ j, Piece.regular ((dilate t U)^51) (pieces (lines δ t U μ β T) A j)
  flow : Strands A E x y
  interior : ∀ z, marks A E y z → fence (n := n) (I := I) S k z = 0
  clear : ClearCuts δ T A (retained (I := I) (N := side n) A E) (lastSpan A y) (firstSpan A x)
  size : ∀ j, (track T (lastSpan A y j)).card + (track T (firstSpan A x j)).card ≤ 4*L
  source : ∀ j, ∃ p, (lastSpan A y j).pos p = f j
  target : ∀ j, ∃ p, (firstSpan A x j).pos p = h j
  last : ∀ j, fence S k (f j) = 0
  first : ∀ j, fence S k (h j) = 0
  limit : ∀ j, length G (labelAt m k (f j)) (labelAt m k (h j)) ≤ D

end AH.Sweep.Panel.Collection
