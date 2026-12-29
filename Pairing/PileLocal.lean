module

public import Pairing.PileError

/-! # A single ticket needs no chosen order on its original tile index -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.ArrayCore Wick.Clock.Strands Beacon Census Census.Group


variable {X I σ κ : Type} [Fintype X] [Fintype I] [Fintype σ] [Fintype κ] [AddCommGroup X]
  {n m k w D a L h₀ M K : ℕ} {T : Record X (side n)} {t U μ β ν H b' : ℝ}
  {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)} {S B : Finset (Label m X)}
  {R : Finset (Coord n)} {A : σ → Placed (Depth (side n) (width X I)) X}
  {E : Finset σ} {x y : κ → σ} {f h : κ → Point X I (side n)}
local notation "Λ" => lines δ t U μ β T
local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I
local notation "x₀" => (dt (side n) * (β*U/2))

set_option maxHeartbeats 500000 in
theorem Ticket.price (g : Ticket δ t U μ β i T G M K L a k D R S B A E x y f h)
    (he : side n = side m*k) (hk : 0 < k)
    (hI : Fintype.card I ≤ 3) (hsim : Simple δ)
    (ht : 0 < t) (hβ : 0 < β) (hu : 0 < U)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν)
    (hy : 1024 ≤ Y) (hbb : 256 ≤ b') (hyb : b'^(D+8) ≤ Y)
    (hw : 1 ≤ β*scale t U/(side m:ℝ)) (he₀ : β*scale t U/(side m:ℝ) ≤ Y)
    (hd₀ : 300 ≤ a) (hgap : GapScales (dt (side n)*(β*U/2)) Y L h₀)
    (hT : (occupiedSteps T).card ≤ L)
    (hS : duration R (β*scale t U) ≤ H)
    (hm : 0 ≤ Records.mass U β T) (hμ' : μ+U/2 ≤ 0) :
    original δ t U μ β i T ≤
      ((∏ j ∈ E, (pieces Λ A j).volume^2) *
        Real.exp (toll δ t U μ β T A E + allowance d₀ K M (Fintype.card κ) B.card H Y x₀)) *
      forced δ t U μ β i f h (toggle (marks A E y) T) := by
  let _ : LinearOrder σ :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  exact strand_price G he hk hI hsim ht hβ hu hn hv hμ hy hbb hyb hw he₀ hd₀ hgap hT
    g.tiled g.depth g.rim g.pos g.visible g.alone g.area hS g.tile g.count g.regular hm
    g.flow hμ' g.interior g.clear g.size g.source g.target g.last g.first g.limit

end AH.Sweep.Panel.Collection
