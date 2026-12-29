module

public import Pairing.SeasonWatch
public import Pairing.SeasonTrio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Screening the entire middle buffer for too many background seeds -/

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
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

local notation "𝘑₁" => (F.bins (𝕍.middle.post,some false))

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning
local notation "𝘕₁" => (occupancyCap I K₃ ν)

open Census.Face

variable [NeZero (cell K₃ ν)]

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}

local notation "𝘛₃" => (Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')

variable {kind : CheckKind} {E₇ : ℝ} {P₇ : C → Finset X}

variable {D₈ : ℝ} {u₈ : ℕ}

variable {p₈ : ℝ}
local notation "𝘞₄" => (watchMetric I d)
local notation "𝘞₆" => (tighten (tighten p₈))

variable {C₈ : ℝ}
local notation "𝘟₄" => (tighten (tighten 𝘞₆))
local notation "𝘟₅" => (Outlook I m σ D₈ K₃ v r u₈ p₈ C₈)
local notation "𝘟₆" => (r+pad m)
local notation "𝘟₇" => (alarm G 𝜋₅ d (𝘟₆+1) K₃ ν 𝘑₁ 𝘏₂ true)
local notation "𝘟₈" => (capped G 𝘏₉ 𝘏₂ w 𝘕₁ T)
local notation "𝘟₉" => (sounded I 𝜋₅ d B₉ 𝘑₁ 𝘏₂ T c)

include ha in
set_option maxHeartbeats 1600000 in
theorem crowded [Fintype C] (h : 𝘛₃) (hv : 𝘟₅) :
    (Rare ((σ₆).law (h.samples o).mass.positive) 𝘞₄) 𝘟₇ 𝘟₄ := by
  have hd := h.conditions
  have hd₀ : 0 ≤ τ₆ := by
    have := hd.hop; have := hd.pair; have := hd.temp
    unfold AH.scale; positivity
  have ht := (ha.ticks_le hd₀ hd.fast (𝕍.middle.post,some false)).trans h.delay
  have hl : 0 < (𝘑₁).len :=
    lt_of_lt_of_le (Nat.mul_pos (by decide) F.pos) (F.length_bound _).1
  have hm := h.season.coupled
  have he := h.season.width
  have hi := h.season.plan.dim
  obtain ⟨j,hj⟩ := h.even
  have hh := reserve_cap hm hv.count
  subst w
  exact watch_rare I (A.rare G o h.mesh A.measure (fun _ _ => le_rfl) h.growth
    (by decide) (h.samples o).mass hm.cold hi h.food.stock hj hl ht (sq_nonneg _) hh 𝘏₂ true)

set_option maxHeartbeats 1300000 in
theorem cap_middle [Fintype C] (h : 𝘛₃) (hc : 𝘍₇) (ht : 𝘐₈) (hy : c ∉ 𝘟₇ T) :
    𝘟₈ := by
  have he := (A.safe o G 𝕍 ht).2
  have hy' : 𝘟₉ := by
    intro x hx
    have hi : x ∈ 𝘏₆ := in_area.mpr hx
    exact (𝕍.middle.read hc he.seen (he.free _ (by simp [Trio.Views.rows]))
      (y := ⟨x,hi⟩) rfl).2
  have hw := h.season.width
  subst w
  have hr := A.read G o h.mesh A.measure (fun _ _ => le_rfl) hy' hy
  exact A.lists o G h.mesh A.measure (fun _ _ => le_rfl) (Subset.refl _)
    (h.season.coupled.density I).1.le hr

end Atlas

end AH.Mosaic
