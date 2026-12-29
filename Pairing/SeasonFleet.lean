module

public import Pairing.SeasonSeams
public import Pairing.RideLaunch
public import Pairing.RideSerial
public import Pairing.RideHalves
public import Pairing.TrioRead
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Actual complete families with the same two physical clocks at every accepted cell -/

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
local notation "𝘍₂" => (budget 𝑑₄ w B₉)

variable {N : ℕ}
local notation "𝘍₇" => (F.Timing δ t U μ β ν η 𝘌₀ 𝘌₃ 8 256 j₁ j₂ K L' h' 300 m' k' 𝘌₅)
local notation "𝘎₀" => (fun x => rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B₉ x))

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘎₄" => (𝕍.rows V₆)
local notation "𝘎₆" => (tighten (tighten p))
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
local notation "𝘐₆" => (Survey 𝘏₇ δ 𝘏₈ 𝒮₉ 𝒟₉ t U μ β ν η K 𝘍₂ L' h' 𝘌₀ 𝘌₃ 8 𝑓₉ 𝑔₉ m' k' 300 𝘌₅ 256)
local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face

variable [NeZero (cell K₃ ν)]

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}

local notation "𝘛₃" => (Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')

variable {kind : CheckKind} {E₇ : ℝ} {P₇ : C → Finset X}

variable {D₈ : ℝ} {u₈ : ℕ}

variable {p₈ : ℝ}

variable {C₈ : ℝ}

variable {u₉ : Bool × Bool} {b₉ : C → X}

variable {ι₈ : Type} [Fintype ι₈] {x₈ : ι₈ ↪ X} {Z₈ : ℝ}

variable {q₉ : ℝ}

open Heat.Motion.Passage
variable {τ₇ : Stamp (AH.side n') (Sweep.width X I)}
local notation "𝘥₅" => (pinSlot X I)
local notation "𝘥₉" => (𝘥₅ 𝘏₂)

local notation "𝘦₀" => (F.portion (And.left (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₁" => (F.portion (And.right (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₂" => (Bin.indices (Trio.full 𝘦₀))
local notation "𝘦₃" => (Bin.indices (Trio.full 𝘦₁))
local notation "𝘦₄" => (F.bins ∘ 𝘑₇)
local notation "𝘦₅" => (F.bins ∘ 𝘑₈)
local notation "𝘦₆" => (𝘥₅ 𝘏₁)
local notation "𝘦₇" => (𝘥₅ 𝘏₃)
local notation "𝘦₈" => (Within X I 𝘦₂ 𝘦₆ 𝘥₉)
local notation "𝘦₉" => (Within X I 𝘦₃ 𝘥₉ 𝘦₇)

local notation "𝘧₅" => (seated I 𝘏₆ 𝒮₉ 𝒟₉ T L' 𝑓₉ 𝑔₉ 𝘏₂ 𝘏₉)
local notation "𝘧₆" => (Fleet δ 𝘏₆ 𝒮₉ 𝒟₉ T K L' h' 𝑓₉ 𝘏₂ 𝑔₉ (𝑎₅ r c) 𝘏₉)
local notation "𝘧₇" => (Serial 𝒟₉ 𝘑₇ 𝘦₂ L' 𝑓₉ 𝑔₉ 𝘏₁ 𝘏₂)
local notation "𝘧₈" => (Serial 𝒟₉ 𝘑₈ 𝘦₃ L' 𝑓₉ 𝑔₉ 𝘏₂ 𝘏₃)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

include ha in
theorem launch [Fintype C] (h : 𝘛₃) (hf : 𝘐₇) (hc : 𝘍₇) (ht : 𝘐₈) [Nonempty ↥𝘏₆] :
    Nonempty (𝘧₆ (Subtype.val : ↥𝘧₅ → X)) := by
  have hv : 𝘏₂ = 𝘏₁ ∨ 𝘏₂ = 𝘏₂ ∨ 𝘏₂ = 𝘏₃ := .inr (.inl rfl)
  have hs := A.angle_sight (c := c) o G 𝕍 h.mesh ha hc hf hv
  have he := A.inspect (p := 𝘎₆) o G 𝕍 h.mesh h.growth h.season.regime hc ht hv
  have h₀ : 𝘐₆ := hc.survey i (home_width (A.area_budget o G h.mesh h.growth c))
  exact h₀.launch hs he (𝕍.clocks ha).2.1 (A.tethered o G 𝕍 ht)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

theorem Run.serial [Fintype C] (h : 𝘛₃) (hc : 𝘍₇) :
    𝘧₇ ∧ 𝘧₈ ∧ 𝘦₈ ∧ 𝘦₉ ∧ twoBins 𝘦₄ ∧ twoBins 𝘦₅ := by
  have hl : 0 < a' := by rw [h.season.scale]; exact (Trio.span_units h.season.large).1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := 𝕍.ribbons ha hl hc.positive (by have := hc.reserve; omega)
  obtain ⟨hu,hv,hw⟩ := 𝕍.clocks ha
  obtain ⟨he,hf⟩ := 𝕍.ordered hl h.pos
  exact ⟨⟨hu.front hv,h₁,𝕍.start.lower,he.le,𝕍.middle.upper.le⟩,
    ⟨hv.rear hw,h₂,𝕍.middle.lower,hf.le,𝕍.finish.upper.le⟩,
    (𝕍.cover ha).1,(𝕍.cover ha).2,h₃,h₄⟩

end Atlas

end AH.Mosaic
