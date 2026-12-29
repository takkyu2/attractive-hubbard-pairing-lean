module

public import Pairing.MosaicInbound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The retained origins map onto all short arrivals of the counting box -/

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
local notation "𝑮₅" => (Mesh (AH.side l) n (4*w))

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}

variable {Z : Type} [Fintype Z] {n' l' M A₀ A₁ L' h' : ℕ} {i : I}
    {E D₀ q p t U μ β ν η : ℝ} {D : Z → Bin n'}
    {S₀ P : Finset (AH.Coord n')} {V : Finset (Fin (AH.side n'))}
    {T : Record X (AH.side n')}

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
local notation "𝘎₆" => (tighten (tighten p))
local notation "𝘎₇" => (Regime m w r A' ν 𝘎₆)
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
local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)
local notation "𝘒₁" => (fun j => Bin.first (F.bins (𝘑₇ j)))
local notation "𝘒₂" => (fun j => Bin.first (F.bins (𝘑₈ j)))

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face
local notation "𝘕₉" => (A.vertex G o (4*w))
local notation "𝘖₀" => (stock G T 𝘏₃ w (𝘕₉ c))
local notation "𝘖₁" => (fun y₉ => shortTrip 𝘒₁ (b₄*σ) (y₉ ∘ 𝘑₇) ∧ shortTrip 𝘒₂ (b₄*σ) (y₉ ∘ 𝘑₈))
local notation "𝘖₂" => (readWord 𝘏₇ δ 𝘏₈ () 𝒮₉ 𝒟₉ T L' 𝑓₉ 𝑔₉ 𝘏₃)
local notation "𝘖₃" => (confined 𝘏₇ I 𝘏₈ () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ 𝘏₉)
local notation "𝘖₅" => (fun y₉ => 𝘖₃ y₉ T ∧ 𝘖₁ (𝘖₂ y₉))
local notation "𝘖₆" => (Finset.filter 𝘖₅ 𝘖₀)

variable [NeZero (cell K₃ ν)]

local notation "𝘘₇" => (fun z₇ => dest δ (𝘖₂ z₇ ∘ 𝘑₇))
local notation "𝘘₈" => (fun z₇ => dest δ (𝘖₂ z₇ ∘ 𝘑₈))

local notation "𝘙₀" => (b₄*σ + b₄*σ ≤ (4*w:ℕ))
local notation "𝘙₁" => (inbound G 𝘕₉ w 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ (𝑎₅ (r+pad m)) (𝑎₅ B₉) 𝘑₆ (b₄*σ))
local notation "𝘙₂" => (rideEnd δ 𝒮₉ 𝒟₉ L' 𝘏₁ 𝘏₃)
local notation "𝘙₃" => (admitted δ 𝒮₉ 𝒟₉ L' 𝘏₁ 𝘏₃ 𝜋₅ 𝘙₁)
local notation "𝘙₄" => (origins I 𝜋₅ d r 𝘏₁ 𝘙₂ 𝘙₃)

omit [NeZero w] in
theorem nearby (h : 𝑮₅) (hb : 𝘙₀) (hx : 𝘖₁ (𝘖₂ x))
    (he : y + 𝘘₇ x + 𝘘₈ x = x) : d (𝜋₅ y) (𝜋₅ x) ≤ 1 := by
  have hs := hx.1.last G
  have ht := hx.2.last G
  have hq : x-y = 𝘘₇ x + 𝘘₈ x := by
    rw [sub_eq_iff_eq_add,add_comm _ y,← add_assoc]
    exact he.symm
  refine A.coarse G o h (R := b₄*σ + b₄*σ) ?_ (by rwa [one_mul])
  rw [hq]
  exact hs.add G ht

set_option maxHeartbeats 1000000 in
theorem manifest [Fintype C] (h : 𝑮₅) (hg : Growth d 1)
    (z : 𝘎₇) (hc : 𝘍₇) (hf : 𝘐₇) (ht : 𝘐₈) (hb : 𝘙₀) (hr : 1 ≤ r) :
    𝘖₆ ⊆ (𝘙₄ T c).image (𝘙₂ T) := by
  intro x hx
  obtain ⟨y,hy,_,he⟩ := A.depart o G 𝕍 ha h hg z hc hf ht hx
  have ht' := ride_end hy
  have hw : 𝜋₅ x = c := A.inner G o h (mem_filter.mp (mem_filter.mp hx).1).2.1
  have hu := A.nearby o G 𝕍 ha h hb (mem_filter.mp hx).2.2 he
  rw [hw] at hu
  refine mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy.started⟩,
    hu.trans hr,?_,?_⟩,ht'⟩
  · rw [ht',hw]
  unfold admitted
  rw [ht']
  exact ⟨hy,by rw [hw]; exact hx⟩

end Atlas

end AH.Mosaic
