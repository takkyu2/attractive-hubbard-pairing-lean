module

public import Pairing.SeasonBundle
public import Pairing.TrioQuiet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for a second observation of every time seam on the same record -/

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
local notation "σ₆" => samples δ t U μ β i N₆

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}
local notation "V₆" => Fintype.card X

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒟₉" => F.bins
local notation "𝒮₉" => F.full.indices
local notation "ℱ₉" => F.offset
local notation "ℛ₉" => (F.offset+p₀*F.period-1)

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
local notation "𝘍₂" => (budget 𝑑₄ w B₉)
local notation "𝘍₃" => (rimMax 𝑑₄ 𝘍₂ 𝘌₁)

variable {N : ℕ}
local notation "𝘍₇" => (F.Timing δ t U μ β ν η 𝘌₀ 𝘌₃ 8 256 j₁ j₂ K L' h' 300 m' k' 𝘌₅)
local notation "𝘎₀" => (fun x => rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B₉ x))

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
local notation "𝘏₇" => (Parcel.home 𝘏₆)
local notation "𝘏₈" => (fun _ : ↥𝘏₆ => ())
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face

variable [NeZero (cell K₃ ν)]
local notation "𝘘₀" => (tighten 𝘎₆)
local notation "𝘘₁" => (tighten 𝘘₀)
local notation "𝘘₃" => (Trio.Sampled δ (𝑎₅ B₉) t U μ β η (targetPrice 𝘘₁ B₉) i G A' K q' W' 𝘍₂ 𝘎₅ 𝘍₃ m' N₆)

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}

local notation "𝘛₃" => (Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')

variable {kind : CheckKind} {E₇ : ℝ} {P₇ : C → Finset X}

variable {D₈ : ℝ} {u₈ : ℕ}

variable {p₈ : ℝ}

variable {C₈ : ℝ}

variable {u₉ : Bool × Bool} {b₉ : C → X}

variable {ι₈ : Type} [Fintype ι₈] {x₈ : ι₈ ↪ X} {Z₈ : ℝ}

variable {q₉ : ℝ}

local notation "𝘤₄" => (slideTime 𝒮₉ (2*L'))
local notation "𝘤₅" => (fun y₇ => Bin.later (F.bins y₇) (2*L'))
local notation "𝘤₆" => Parcel.blot δ (𝑎₅ B₉) t U μ β η i G K L' h' k' 𝘤₄ 𝘤₅ ∅ 𝘎₄ 𝘎₀
local notation "𝘤₇" => (fun T₇ => univ.filter (obstruction 𝘤₆ T₇))
local notation "𝘤₈" => (Equipped 𝘏₇ δ 𝘏₈ () 𝘤₄ 𝘤₅ ∅ 𝘎₄ T K L' h' t U β η)
local notation "𝘤₉" => (c ∉ 𝘤₇ T)
local notation "𝘥₀" => (Cleared δ 𝒮₉ 𝒟₉ T L')
local notation "𝘥₁" => (closeMarks 𝒮₉ T L')

omit [NeZero (cell K₃ ν)] in
include ha in
set_option maxHeartbeats 1800000 in
theorem Run.offset [Fintype C] (h : 𝘛₃) (hc : 𝘍₇) :
    Rare ((σ₆).law (h.samples o).mass.positive) d 𝘤₇ (tighten 𝘘₁) := by
  have ht := h.season.regime
  obtain ⟨hq,_,hp⟩ := target_spec ht.price B₉
  obtain ⟨j,hj⟩ := h.even
  have hz : 𝘘₃ := by rw [ha.total]; exact h.samples o
  have hu : ((2:ℝ)^K)^2 * Census.duration (𝘤₄ ∩ ∅) τ₆ ≤ 1 := by simp [Census.duration]
  have h₀ := hz.parcels
  rw [← ha.total] at h₀
  exact A.obstruction_rare (D := 𝘤₅) (P := ∅) (V := 𝘎₄) o G h.mesh h₀ hz.mass hq.le hc.bounds.hgap hj
    (hc.band.slide (2*L')) hu (𝕍.cost _) h.rows h.pos (A.area_budget o G h.mesh h.growth)
    ha.rows le_rfl (sq_nonneg _) hp

omit [NeZero w] [NeZero (cell K₃ ν)] in
theorem offset_seen [Fintype C] (ht : 𝘤₉) : 𝘤₈ :=
  A.equipped o G fun he => ht (mem_filter.mpr ⟨mem_univ _,he⟩)

omit [NeZero w] [NeZero (cell K₃ ν)] in
theorem all_marks [Fintype C] (hc : 𝘍₇) (ht : 𝘐₈) (hs : 𝘤₉)
    (hx : x ∈ 𝘏₆) : 𝘥₁ x :=
  Trio.twin_marks (A.safe o G 𝕍 ht).2 (A.offset_seen o G 𝕍 hs) hc.positive
    (by have := hc.reserve; omega) hx

omit [NeZero w] [NeZero (cell K₃ ν)] in
theorem clear_faces [Fintype C] (hc : 𝘍₇) (ht : 𝘐₈) (hs : 𝘤₉)
    (hu : 𝘏₅) (hx : innerSite δ 𝘏₆ x) : 𝘥₀ z₀ x := by
  have he : 2*L' ≤ F.edge := by have := hc.reserve; omega
  have ha' := (A.safe o G 𝕍 ht).2
  have hb := A.offset_seen o G 𝕍 hs
  rcases hu with rfl|rfl|rfl
  · exact 𝕍.start.cleared ha' hb hc.positive he hx
  · exact 𝕍.middle.cleared ha' hb hc.positive he hx
  exact 𝕍.finish.cleared ha' hb hc.positive he hx

end Atlas

end AH.Mosaic
