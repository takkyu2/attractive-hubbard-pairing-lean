module

public import Pairing.SeasonDepth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both calibrated half corridors from one local display and one padded clock -/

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

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒟₉" => F.bins
local notation "𝒮₉" => F.full.indices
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

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row

local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₇" => (Parcel.home 𝘏₆)
local notation "𝘏₈" => (fun _ : ↥𝘏₆ => ())
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)
local notation "𝘒₃" => (Heat.ticks 𝒟₉ τ₆)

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

local notation "𝘦₀" => (F.portion (And.left (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₁" => (F.portion (And.right (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₂" => (Bin.indices (Trio.full 𝘦₀))
local notation "𝘦₃" => (Bin.indices (Trio.full 𝘦₁))
local notation "𝘦₄" => (F.bins ∘ 𝘑₇)
local notation "𝘦₅" => (F.bins ∘ 𝘑₈)

local notation "𝘧₅" => (seated I 𝘏₆ 𝒮₉ 𝒟₉ T L' 𝑓₉ 𝑔₉ 𝘏₂ 𝘏₉)

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₂" => (staticPool δ 𝒮₉ 𝒟₉ T L' 𝘏₂ (joinedBand 𝘦₂ 𝘦₃) E₉)

variable {J₇ J₈ : Type}
variable {M₇ : ((Table δ ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))))) κ₉ Ω₉ J₇ J₈))}

variable (g₉ : ((Convoy δ (F.full.indices) (F.bins) T L' (𝕍.middle.row) (𝕍.start.row) (𝕍.finish.row) ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Bin.indices (Trio.full ((F.portion (And.left (Trio.Views.lengths ha 𝕍))))))) ((Bin.indices (Trio.full ((F.portion (And.right (Trio.Views.lengths ha 𝕍))))))) t U μ β α₉ γ₉ p₉ r₉)))

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝘭₂" => (fun j => e₉ j ∈ 𝘏₆)
local notation "𝘭₆" => (fun e₆ => Nonempty (Retain e₆ 𝘏₇ (fun j => e₆ j ∈ 𝘏₆) 𝘏₈ True ()) ∧ Prepared e₆ δ (fun j => e₆ j ∈ 𝘏₆) True 𝘦₂ 𝘦₄ T K L' h' t U β η ∧ Prepared e₆ δ (fun j => e₆ j ∈ 𝘏₆) True 𝘦₃ 𝘦₅ T K L' h' t U β η)
local notation "𝘭₇" => (scanDial e₉ 𝘦₂ T t β h')
local notation "𝘭₈" => (scanDial e₉ 𝘦₃ T t β h')

variable {C₇ : Finset C} {V₇ : X → Prop}
local notation "𝘯₃" => (deepSite δ (𝑎₅ r c))
local notation "𝘯₄" => (fun y₇ => ∃ c₇ ∈ C₇, deepSite δ (𝑎₅ r c₇) y₇)
local notation "𝘯₅" => (mute δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ E₉)
local notation "𝘯₆" => (Road δ T 𝘦₄ 𝘯₅ 𝘪₂ 𝘯₄)
local notation "𝘯₇" => (Road δ T 𝘦₅ 𝘯₅ 𝘪₂ 𝘯₄)
local notation "𝘯₉" => (Fleet.rest (Subtype.val : ↥𝘧₅ → X) E₉)
variable [Nonempty ↥(((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c))] (F₇ : ((((Fleet δ (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T K L' h' ((F.cut j₁ false)) (𝕍.middle.row) ((F.cut j₂ true)) ((area (A.locate G o (4*w)) d) r c) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) (Subtype.val : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) → X))))
local notation "𝘰₃" => (F₇.place 𝘏₁ ∘ 𝘯₉)
local notation "𝘰₄" => (F₇.place 𝘏₂ ∘ 𝘯₉)
local notation "𝘰₅" => ((fun j => F₇.words j ∘ 𝘑₇) ∘ 𝘯₉)
local notation "𝘰₆" => ((fun j => F₇.words j ∘ 𝘑₈) ∘ 𝘯₉)

variable {H₈ : ℝ} {r₈ : ℕ}
local notation "𝘱₀" => (reachSize σ D₈ H₈)
local notation "𝘱₁" => (x ∈ 𝑎₅ 1 c)
local notation "𝘱₂" => (inBox G 𝘱₀)
local notation "𝘱₃" => (𝘱₀ ≤ ((r₈*(4*w):ℕ):ℝ))
local notation "𝘱₄" => (r₈+3 ≤ r)
local notation "𝘱₅" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘱₆" => (𝘒₃ ∘ 𝘑₈)
local notation "𝘱₇" => (Corridor G 𝘦₄ 𝘱₅ 𝘯₆ 𝘭₇ m σ D₈ H₈ η x 𝘰₃ 𝘰₅)
local notation "𝘱₈" => (Corridor G 𝘦₅ 𝘱₆ 𝘯₇ 𝘭₈ m σ D₈ H₈ η x 𝘰₄ 𝘰₆)
local notation "𝘱₉" => (face e₉ 𝘭₂ True)

instance budget_live (a b r : ℕ) : NeZero (budget a b r) := ⟨Nat.succ_ne_zero _⟩

omit [NeZero (cell K₃ ν)] [Nonempty ↥𝘏₆] in
theorem Run.physical_ticks [Fintype C] (h : 𝘛₃) (b : Trio.Slot p₀) :
    0 ≤ 𝘒₃ b := by
  have hb := h.conditions.temp
  have hu := h.conditions.pair
  unfold Heat.ticks Census.duration AH.scale dt
  positivity

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 2400000 in
theorem corridors [Fintype C] (h : 𝘛₃) (hc : 𝘍₇) (he : c ∈ C₇)
    (hx : 𝘱₁) (hh : 𝘱₃) (hr : 𝘱₄) (hη : 12*η ≤ 1)
    (hw : 𝘭₆ e₉) : 𝘱₇ ∧ 𝘱₈ := by
  have hz : ∀ y, 𝘱₂ (y-x) → 𝘯₃ y := fun _ hy => A.depth o G h.mesh hx hy hh hr
  have hu : ∀ y, 𝘱₂ (y-x) → 𝘱₉ y := fun _ hy => A.home_face o G hw.1 (hz _ hy)
  have ht := Run.physical_ticks (F := F) A G h
  have hb := hc.bounds
  have hs : 0 < 2*σ^2 := by have := h.season.large; positivity
  obtain ⟨h₁,_,h₂,_⟩ := A.periods_run G 𝕍 ha h
  obtain ⟨⟨_,h₃⟩,_,h₄⟩ := A.playback (E₉ := E₉) o G 𝕍 ha F₇ h hc he
  exact ⟨prepared_corridor G hb.hsim hw.2.1 hb.ht hb.hβ hb.hu hc.accuracy hη hb.hgap
    (fun _ => rfl) (fun _ => ht _) (hs.trans_le h₁) hu
    ⟨fun k y hy => h₃.1 k y (hz _ hy),fun b y hy => h₃.2 b y (hz _ hy)⟩,
    prepared_corridor G hb.hsim hw.2.2 hb.ht hb.hβ hb.hu hc.accuracy hη hb.hgap
    (fun _ => rfl) (fun _ => ht _) (hs.trans_le h₂) hu
    ⟨fun k y hy => h₄.1 k y (hz _ hy),fun b y hy => h₄.2 b y (hz _ hy)⟩⟩

end Atlas

end AH.Mosaic
