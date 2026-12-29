module

public import Pairing.SeasonNet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Contact bounds on any selected background at the two endpoints of either half -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Spectral Census.Group.Heat.Motion Sweep.Panel
namespace Atlas
variable {C : Type} {d : C → C → ℕ} (A : Atlas I C n d)
    (g : Grid δ L) (o : X) {x y : X} {r : ℕ} {R : ℝ}

open Veil Swarm Sweep.Beacon
variable {d' : C → C → ℕ} {B : ℕ} {c : C} {z : X}
variable [NeZero L]

open Census.Group.Heat
variable {K j : ℕ} {S : Finset C} {H : ℝ} [NeZero w]
local notation "𝑑₄" => Fintype.card I

open Census.Group Records Sweep
variable {l : ℕ} (G : Spectral.Grid δ (AH.side l)) {a : ℕ}
local notation "𝜋₅" => A.locate G o (4*w)
local notation "𝑎₅" => area 𝜋₅ d

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}

variable {Z : Type} [Fintype Z] {n' l' M A₀ A₁ L' h' : ℕ} {i : I}
    {E D₀ q p t U μ β ν η : ℝ} {D : Z → Bin n'}
    {S₀ P : Finset (AH.Coord n')} {V : Finset (Fin (AH.side n'))}
    {T : Record X (AH.side n')}
local notation "τ₆" => (β*scale t U)

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}
local notation "V₆" => Fintype.card X

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒟₉" => F.bins
local notation "𝒮₉" => F.full.indices
local notation "ℱ₉" => F.offset
local notation "ℛ₉" => (F.offset+p₀*F.period-1)
local notation "𝑓₉" => (F.cut j₁ false)
local notation "𝑔₉" => (F.cut j₂ true)

open Wick.Clock Collection

variable {b₀ K₀ : ℕ}

open Filter Topology
variable {A' q' W' : ℕ} {ξ : ℝ}
local notation "𝘌₀" => (Trio.schedule A')
local notation "𝘌₁" => (Trio.runLength A' + 1)
local notation "𝘌₃" => (Trio.bottom q' W')
local notation "𝘌₅" => (widthBound 𝑑₄ w (r+pad m+1) + 𝘌₁)

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)

variable {N : ℕ}
local notation "𝘍₇" => (F.Timing δ t U μ β ν η 𝘌₀ 𝘌₃ 8 256 j₁ j₂ K L' h' 300 m' k' 𝘌₅)
local notation "𝘎₀" => (fun x => rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B₉ x))

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘎₄" => (𝕍.rows V₆)
local notation "𝘎₉" => Parcel.blot δ (𝑎₅ B₉) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved 𝘎₄ 𝘎₀
local notation "𝘏₀" => (fun s₇ T₇ x₇ => obstruction 𝘎₉ T₇ x₇ ∨ escape I (𝑎₅ r) (𝑎₅ (r+pad m)) (𝑎₅ B₉) F j₁ j₂ s₇ L' T₇ x₇)
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row
local notation "𝘏₄" => tripleSet (𝘏₀ 𝘏₁) (𝘏₀ 𝘏₂) (𝘏₀ 𝘏₃)

local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₇" => (Parcel.home 𝘏₆)
local notation "𝘏₈" => (fun _ : ↥𝘏₆ => ())
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

local notation "𝘑₁" => (F.bins (𝕍.middle.post,some false))

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)
local notation "𝘒₁" => (fun j => Bin.first (F.bins (𝘑₇ j)))
local notation "𝘒₂" => (fun j => Bin.first (F.bins (𝘑₈ j)))
local notation "𝘒₃" => (Heat.ticks 𝒟₉ τ₆)

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face

variable [NeZero (cell K₃ ν)]

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}

local notation "𝘛₃" => (Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')

variable {kind : CheckKind} {E₇ : ℝ} {P₇ : C → Finset X}

variable {D₈ : ℝ} {u₈ : ℕ}

local notation "𝘝₆" => (stableTrip m σ 𝘒₁ (𝘒₃ ∘ 𝘑₇) (I := I))
local notation "𝘝₇" => (stableTrip m σ 𝘒₂ (𝘒₃ ∘ 𝘑₈) (I := I))

variable {p₈ : ℝ}
local notation "𝘟₀" => (fun g₇ => 𝘝₆ (g₇ ∘ 𝘑₇) ∧ 𝘝₇ (g₇ ∘ 𝘑₈))

variable {C₈ : ℝ}
local notation "𝘟₅" => (Outlook I m σ D₈ K₃ v r u₈ p₈ C₈)
local notation "𝘟₆" => (r+pad m)
local notation "𝘟₇" => (alarm G 𝜋₅ d (𝘟₆+1) K₃ ν 𝘑₁ 𝘏₂ true)
local notation "𝘠₁" => (fun c₉ => flagged 𝘑₆ (Parcel.home (𝑎₅ B₉ c₉)) δ (fun _ => ()) () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₂ (𝑎₅ 𝘟₆ c₉) (fun g₇ j₇ => ¬(𝘝₆ g₇ ∧ 𝘝₇ j₇)))
local notation "𝘠₂" => (fun T₇ c₉ => c₉ ∉ 𝘏₄ T₇ ∧ CheckKind.detected G (𝑎₅ 𝘟₆ c₉) (𝑎₅ 𝘟₆ c₉) (𝘠₁ c₉) T₇ CheckKind.single)
local notation "𝘠₃" => (confined 𝘏₇ I 𝘏₈ () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₂ 𝘏₉)
local notation "𝘠₄" => (readWord 𝘏₇ δ 𝘏₈ () 𝒮₉ 𝒟₉ T L' 𝑓₉ 𝑔₉ 𝘏₂)
local notation "𝘠₅" => (flaggedSet 𝘠₂)

variable {u₉ : Bool × Bool} {b₉ : C → X}
local notation "𝘠₆" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘠₇" => (𝘒₃ ∘ 𝘑₈)
local notation "𝘠₈" => (fun c₉ => NetPlan.select δ 𝘒₁ 𝘒₂ 𝘠₆ 𝘠₇ (b₉ c₉))
local notation "𝘠₉" => (fun c₉ u₇ => channel 𝘑₆ (Parcel.home (𝑎₅ B₉ c₉)) δ (fun _ => ()) () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₂ (𝑎₅ 𝘟₆ c₉) G m σ C₈ (𝘠₈ c₉ u₇))
local notation "𝘡₂" => (Motion.allowance I m σ)
local notation "𝘡₆" => (menuPassed (𝑎₅ 𝘟₆) 𝘠₉ 𝘡₂)
local notation "𝘡₇" => (fun T₇ c₉ => c₉ ∉ 𝘏₄ T₇ ∧ c₉ ∉ 𝘟₇ T₇ ∧ ¬𝘡₆ T₇ c₉)
local notation "𝘡₈" => (flaggedSet 𝘡₇)

variable {ι₈ : Type} [Fintype ι₈] {x₈ : ι₈ ↪ X} {Z₈ : ℝ}
local notation "𝘢₀" => (trioSet 𝘟₇ 𝘠₅ 𝘡₈)
local notation "𝘢₁" => (c ∉ 𝘢₀ T)
local notation "𝘢₂" => (regime I m σ)
local notation "𝘢₃" => ((runway I m σ)^2)
local notation "𝘢₄" => (permission I m σ)
local notation "𝘢₅" => (opposite 𝘒₁)
local notation "𝘢₆" => (opposite 𝘒₂)
local notation "𝘢₇" => (fun i₉ => 𝘠₄ (x₈ i₉) ∘ 𝘑₇)
local notation "𝘢₈" => (fun i₉ => 𝘠₄ (x₈ i₉) ∘ 𝘑₈)
local notation "𝘢₉" => (fun i₉ => x₈ i₉ - dest δ (𝘢₇ i₉))
local notation "𝘣₀" => (fun i₉ => 𝘢₉ i₉ - b₉ c)
local notation "𝘣₁" => (fun i₉ => b₉ c - x₈ i₉)
local notation "𝘣₂" => (fun i₉ => x₈ i₉ - b₉ c)
local notation "𝘣₃" => (fun i₉ => b₉ c - x₈ i₉ - dest δ (𝘢₈ i₉))
local notation "𝘣₄" => (Motion.cheap G 𝘣₀ 𝘢₇ 𝘢₂ 𝘒₁ 𝘠₆ 𝘢₃ Z₈ 𝘢₄)
local notation "𝘣₅" => (Motion.cheap G 𝘣₁ 𝘢₇ 𝘢₂ 𝘢₅ 𝘠₆ 𝘢₃ Z₈ 𝘢₄)
local notation "𝘣₆" => (Motion.cheap G 𝘣₂ 𝘢₈ 𝘢₂ 𝘒₂ 𝘠₇ 𝘢₃ Z₈ 𝘢₄)
local notation "𝘣₇" => (Motion.cheap G 𝘣₃ 𝘢₈ 𝘢₂ 𝘢₆ 𝘠₇ 𝘢₃ Z₈ 𝘢₄)

set_option maxHeartbeats 2000000 in
theorem affordable [Fintype C] (h : 𝘛₃) (hc : 𝘍₇) (hv : 𝘟₅) (ht : 𝘐₈)
    (hu : 𝘢₁) (hx : ∀ j, x₈ j ∈ 𝘏₉) (hf : ∀ j, 𝘠₃ (x₈ j) T)
    (hz : Z₈ ≤ C₈*σ) :
    (∀ j, 𝘟₀ (𝘠₄ (x₈ j))) ∧ 𝘣₄ ∧ 𝘣₅ ∧ 𝘣₆ ∧ 𝘣₇ := by
  obtain ⟨h₁,h₂,h₃⟩ := trio_out.mp hu
  have he : 𝘡₆ T c := Classical.byContradiction fun ha' =>
    h₃ (mem_flagged.mpr ⟨ht,h₁,ha'⟩)
  have h₄ := A.channels_at (c := c) (b₉ := b₉) o G 𝕍 ha h hc
  exact ⟨fun j => A.background_at o G 𝕍 ha ht h₂ (hx j) (hf j),
    four_readings 𝘑₆ hx hf h₄ he hv.review.scale.broad hv.network hz⟩

end Atlas

end AH.Mosaic
