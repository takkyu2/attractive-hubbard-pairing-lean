module

public import Pairing.SeasonThin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint clock and per-mark charges for all tests on a run -/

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

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘎₅" => (p₀*2*(2*V₆+1)+3)
local notation "𝘎₆" => (tighten (tighten p))
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row

local notation "𝘏₅" => (z₀ = 𝘏₁ ∨ z₀ = 𝘏₂ ∨ z₀ = 𝘏₃)

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)
local notation "𝘑₉" => (Heat.Windows.afterView 𝘑₆)
local notation "𝘒₃" => (Heat.ticks 𝒟₉ τ₆)
local notation "𝘒₄" => (∑ j, 𝘒₃ (𝘑₇ j))
local notation "𝘒₅" => (∑ j, 𝘒₃ (𝘑₈ j))
local notation "𝘒₆" => (Heat.bias (w:ℝ))
local notation "𝘒₇" => (Heat.price I 𝘒₄ 𝘒₆ * Heat.price I 𝘒₅ 𝘒₆)
local notation "𝘒₈" => (Census.duration 𝒮₉ τ₆)
local notation "𝘓₃" => (Trio.flank A' a')

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning
local notation "𝘔₁" => (physicalFactor K₃)
local notation "𝘔₂" => (bandPrice K₃)
local notation "𝘔₃" => (scanFactor I 𝘔₂ 𝘔₁)
local notation "𝘔₄" => (seedRate I m w 𝘔₁)
local notation "𝘔₅" => (𝘔₃*Census.Group.Heat.Motion.fill I m/(w:ℝ)^2)
local notation "𝘔₆" => (perSeed I 𝘌₀ η 8 (dilate t U) ν 𝘒₈ (w:ℝ) 𝘔₄)
local notation "𝘕₁" => (occupancyCap I K₃ ν)

open Census.Face

variable [NeZero (cell K₃ ν)]
local notation "𝘘₀" => (tighten 𝘎₆)
local notation "𝘘₁" => (tighten 𝘘₀)
local notation "𝘘₃" => (Trio.Sampled δ (𝑎₅ B₉) t U μ β η (targetPrice 𝘘₁ B₉) i G A' K q' W' 𝘍₂ 𝘎₅ 𝘍₃ m' N₆)

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}

local notation "𝘛₃" => (Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')

local notation "𝘛₅" => (MidClock (Heat.Windows.before 𝘑₆) 𝒟₉ z₀ ∨ MidClock 𝘑₆ 𝒟₉ z₀ ∨ MidClock 𝘑₉ 𝒟₉ z₀)
local notation "𝘛₆" => (∑ j, 𝘒₃ ((Heat.Windows.early 𝘑₆) j))
local notation "𝘛₇" => (∑ j, 𝘒₃ ((Heat.Windows.late 𝘑₆) j))
local notation "𝘛₈" => (𝘔₆*𝘒₇ ≤ 𝘔₅)
local notation "𝘛₉" => (0 ≤ 𝘔₄)

omit [NeZero (cell K₃ ν)] in
include o in
set_option maxHeartbeats 1100000 in
theorem ticket_run [Fintype C] (h : 𝘛₃) (hc : 𝘍₇) :
    𝘛₈ ∧ 𝘛₉ ∧ 1 ≤ (w:ℝ) ∧ (w:ℝ) ≤ AH.side l ∧ 2 ≤ 𝘕₁ := by
  have hs : 𝘘₃ := by rw [ha.total]; exact h.samples o
  have he := h.season
  have hh := he.coupled
  have ht : (w:ℝ) ≤ AH.side l :=
    Nat.cast_le.mpr (le_trans (by omega : w ≤ 4*w) h.enough)
  refine ⟨A.ticket (p := 𝘎₆) o G 𝕍 ha he.regime hc hs h.conditions hh he.width,
    (rate_pos hh.unit hh.factor).le,he.large.trans he.small,ht,?_⟩
  rw [Thinning.cap_eq]
  linarith only [he.supply,he.plan.names]

omit [NeZero (cell K₃ ν)] in
theorem periods_run [Fintype C] (h : 𝘛₃) :
    2*σ^2 ≤ 𝘒₄ ∧ 𝘒₄ ≤ 4*σ^2 ∧ 2*σ^2 ≤ 𝘒₅ ∧ 𝘒₅ ≤ 4*σ^2 ∧
      (w:ℝ)^2 ≤ 𝘛₆ ∧ (w:ℝ)^2 ≤ 𝘛₇ := by
  have hh : w*w ≤ 𝘓₃ := by
    rw [h.season.scale,h.season.block]
    exact (Nat.le_add_right _ _).trans (Trio.flank_size h.season.large).1
  exact 𝕍.duration_at ha h.conditions.slow h.conditions.fast hh h.season.large h.season.scale

omit [NeZero w] in
theorem three_clocks (hu : 𝘏₅) : 𝘛₅ := by
  obtain ⟨h₁,h₂,h₃⟩ := 𝕍.clocks ha
  rcases hu with rfl|rfl|rfl
  · exact .inl h₁
  · exact .inr (.inl h₂)
  exact .inr (.inr h₃)

end Atlas

end AH.Mosaic
