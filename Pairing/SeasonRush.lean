module

public import Pairing.SeasonNearby
public import Pairing.PickRush
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Motion on both sides of the middle face at the physical recording price -/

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
local notation "N₆" => AH.side n'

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
local notation "𝑑₈" => (dt N₆*τ₆)
local notation "𝛺₈" => (dt N₆*(β*U/2))

variable {b₀ K₀ : ℕ}

open Filter Topology
variable {A' q' W' : ℕ} {ξ : ℝ}
local notation "𝘌₀" => (Trio.schedule A')
local notation "𝘌₁" => (Trio.runLength A' + 1)
local notation "𝘌₃" => (Trio.bottom q' W')
local notation "𝘌₅" => (widthBound 𝑑₄ w (r+pad m+1) + 𝘌₁)

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)
local notation "𝘍₂" => (budget 𝑑₄ w B₉)
local notation "𝘍₃" => (rimMax 𝑑₄ 𝘍₂ 𝘌₁)

variable {N : ℕ}
local notation "𝘍₇" => (F.Timing δ t U μ β ν η 𝘌₀ 𝘌₃ 8 256 j₁ j₂ K L' h' 300 m' k' 𝘌₅)
local notation "𝘎₀" => (fun x => rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B₉ x))
local notation "𝘎₂" => (rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B₉ c))

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘎₄" => (𝕍.rows V₆)
local notation "𝘎₅" => (p₀*2*(2*V₆+1)+3)
local notation "𝘎₆" => (tighten (tighten p))
local notation "𝘎₉" => Parcel.blot δ (𝑎₅ B₉) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved 𝘎₄ 𝘎₀
local notation "𝘏₀" => (fun s₇ T₇ x₇ => obstruction 𝘎₉ T₇ x₇ ∨ escape I (𝑎₅ r) (𝑎₅ (r+pad m)) (𝑎₅ B₉) F j₁ j₂ s₇ L' T₇ x₇)
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row
local notation "𝘏₄" => tripleSet (𝘏₀ 𝘏₁) (𝘏₀ 𝘏₂) (𝘏₀ 𝘏₃)

local notation "𝘏₅" => (z₀ = 𝘏₁ ∨ z₀ = 𝘏₂ ∨ z₀ = 𝘏₃)
local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)
local notation "𝘐₂" => (slab m' k' (Fin.val 𝑓₉) ((Fin.val 𝑔₉)+2*V₆) 𝘏₉)
local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')
local notation "𝘐₉" => ((1+6*η)^K * Real.exp (walkError 𝑑₄ 0 𝘍₂ K (Finset.card 𝘎₂) 𝘌₀ η 8 (L'*𝑑₈) (dilate t U) 𝛺₈))

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)
local notation "𝘒₁" => (fun j => Bin.first (F.bins (𝘑₇ j)))
local notation "𝘒₂" => (fun j => Bin.first (F.bins (𝘑₈ j)))
local notation "𝘒₃" => (Heat.ticks 𝒟₉ τ₆)
local notation "𝘒₆" => (Heat.bias (w:ℝ))
variable {a₈ : ℕ}
local notation "𝘓₂" => Witness δ t U μ β 𝘌₀ i G 𝘍₂ K L' 300 k' 𝘌₅ 𝒮₉ 𝘐₂ 𝘎₂ 𝘏₆ (𝑎₅ a₈ c) 𝑓₉ 𝑔₉

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning
local notation "𝘔₁" => (physicalFactor K₃)
local notation "𝘔₂" => (bandPrice K₃)
local notation "𝘔₃" => (scanFactor I 𝘔₂ 𝘔₁)
local notation "𝘔₄" => (seedRate I m w 𝘔₁)
local notation "𝘔₅" => (𝘔₃*Census.Group.Heat.Motion.fill I m/(w:ℝ)^2)

open Census.Face

variable [NeZero (cell K₃ ν)]
local notation "𝘘₀" => (tighten 𝘎₆)
local notation "𝘘₁" => (tighten 𝘘₀)
local notation "𝘘₃" => (Trio.Sampled δ (𝑎₅ B₉) t U μ β η (targetPrice 𝘘₁ B₉) i G A' K q' W' 𝘍₂ 𝘎₅ 𝘍₃ m' N₆)

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}

local notation "𝘛₃" => (Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')

local notation "𝘜₀" => (𝘓₂ z₀ E₄)

variable {kind : CheckKind} {E₇ : ℝ} {P₇ : C → Finset X}

variable {D₈ : ℝ} {u₈ : ℕ}
local notation "𝘝₁" => (Patrol I m σ D₈ (watchRegion I v r) (u₈*Real.exp 1))

local notation "𝘝₆" => (stableTrip m σ 𝘒₁ (𝘒₃ ∘ 𝘑₇) (I := I))
local notation "𝘝₇" => (stableTrip m σ 𝘒₂ (𝘒₃ ∘ 𝘑₈) (I := I))
local notation "𝘝₈" => (rushFee I m σ)
local notation "𝘝₉" => (fun c₉ => flagged 𝘑₆ (Parcel.home (𝑎₅ B₉ c₉)) δ (fun _ => ()) () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ z₀ (𝑎₅ (r+pad m) c₉) (fun g₇ j₇ => ¬(𝘝₆ g₇ ∧ 𝘝₇ j₇)))
local notation "𝘞₁" => (𝘔₅*𝘝₈)

omit [NeZero (cell K₃ ν)] in
include ha in
set_option maxHeartbeats 1500000 in
theorem rushing [Fintype C] (h : 𝘛₃) (hf : 𝘐₇) (hc : 𝘍₇)
    (hj : a₈ ≤ r+pad m) (hu : 𝘏₅) (ht : 𝘝₁) (he : (∀ T₇ ∈ E₄, c ∉ 𝘏₄ T₇)) :
    𝘜₀ (𝘝₉ c) 𝘒₆ 𝘔₄ 𝘐₉ 𝘞₁ := by
  let _ : Nonempty ↥𝘏₆ := (A.area_live G o h.mesh A.measure B₉ c).to_subtype
  have hs : 𝘘₃ := by rw [ha.total]; exact h.samples o
  have hs' := A.angle_sight (c := c) o G 𝕍 h.mesh ha hc hf hu
  have h₀ := (A.survey_price (p := 𝘎₆) (c := c) o G h.mesh h.growth hs ha hc).1
  have hm := three_clocks 𝕍 ha hu
  obtain ⟨_,ht₁,_,ht₂,he₁,he₂⟩ := A.periods_run G 𝕍 ha h
  obtain ⟨hp,hr,hl,hL,_⟩ := A.ticket_run o G 𝕍 ha h hc
  refine h₀.rush 𝘑₆ hs' hm (fun j _ => j.property)
    (fun T hT => A.inspect (p := 𝘎₆) o G 𝕍 h.mesh h.growth h.season.regime hc (he T hT) hu)
    hl hL hc.ticks he₁ he₂ (area_mono hj) hr hp
    ht.broad ht.high h.season.small ht₁ ht₂

end Atlas

end AH.Mosaic
