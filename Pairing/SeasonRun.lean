module

public import Pairing.SeasonStock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical runs share one time mesh across every choice of spatial origin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}

variable {X : Type} [Fintype X] [AddCommGroup X] {δ : I → X}
    {l : ℕ} (G : Spectral.Grid δ (side l))

variable {C : Type} [Fintype C] {d : C → C → ℕ} {n n' k' h' L' l' : ℕ}
    (A : Atlas I C n d) [NeZero w]

structure Run (G : Spectral.Grid δ (side l)) (A : Atlas I C n d) (i : I)
    (K₃ v b q p H ν σ t U μ β η : ℝ)
    (r m w a A' K q' W' m' n' k' L' h' : ℕ) [NeZero w] : Prop where
  season : Season I K₃ v b q p H r ν m w σ a A'
  coarse : Coarse A' (β*AH.scale t U) m'
  mesh : Mesh (side l) n (4*w)
  growth : Growth d 1
  enough : 4*w ≤ side l
  sizes : Trio.Sizes A' K q' W'
  delay : (4/3)/(q':ℝ) ≤ Census.Face.readDelay (Fintype.card I:ℝ) (baseDensity I K₃ ν/10^20)
  even : ∃ j, side n' = j+j
  rows : side n' = side m'*k'
  pos : 0 < k'
  divide : Trio.denom q' W' ∣ k'
  gap : GapScales (dt (side n')*(β*U/2)) (dilate t U) L' h'
  food : Rations G i m w K₃ ν t U μ β (Trio.angle A' q' W' m') (side n')
  conditions : Trio.Conditions δ t U μ β ν η 256 q' W' 300
    (widthBound (Fintype.card I) w (r+pad m+1) + (Trio.runLength A' + 1)) m'
  samples : ∀ o, Trio.Sampled δ (area (A.locate G o (4*w)) d (r+pad m+1+1))
    t U μ β η (targetPrice (tighten (tighten (tighten (tighten p)))) (r+pad m+1+1)) i G
    A' K q' W' (budget (Fintype.card I) w (r+pad m+1+1))
    (Trio.periods A' q'*2*(2*Fintype.card X+1)+3)
    (rimMax (Fintype.card I) (budget (Fintype.card I) w (r+pad m+1+1)) (Trio.runLength A'+1))
    m' (side n')

end AH.Mosaic.Atlas
