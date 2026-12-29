module

public import Pairing.SeasonRoad
public import Pairing.BlendFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The background before and after the midpoint is the measured subfamily of unselected labels -/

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
local notation "𝘍₂" => (budget 𝑑₄ w B₉)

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
local notation "𝘠₄" => (readWord 𝘏₇ δ 𝘏₈ () 𝒮₉ 𝒟₉ T L' 𝑓₉ 𝑔₉ 𝘏₂)

variable {u₉ : Bool × Bool} {b₉ : C → X}

variable {ι₈ : Type} [Fintype ι₈] {x₈ : ι₈ ↪ X} {Z₈ : ℝ}

variable {q₉ : ℝ}

open Heat.Motion.Passage
variable {τ₇ : Stamp (AH.side n') (Sweep.width X I)}

local notation "𝘧₅" => (seated I 𝘏₆ 𝒮₉ 𝒟₉ T L' 𝑓₉ 𝑔₉ 𝘏₂ 𝘏₉)

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}

variable {J₇ J₈ : Type}
variable {M₇ : ((Table δ ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))))) κ₉ Ω₉ J₇ J₈))}

variable (g₉ : ((Convoy δ (F.full.indices) (F.bins) T L' (𝕍.middle.row) (𝕍.start.row) (𝕍.finish.row) ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Bin.indices (Trio.full ((F.portion (And.left (Trio.Views.lengths ha 𝕍))))))) ((Bin.indices (Trio.full ((F.portion (And.right (Trio.Views.lengths ha 𝕍))))))) t U μ β α₉ γ₉ p₉ r₉)))

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

variable {C₇ : Finset C} {V₇ : X → Prop}
local notation "𝘯₉" => (Fleet.rest (Subtype.val : ↥𝘧₅ → X) E₉)
variable [Nonempty ↥(((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c))] (F₇ : ((((Fleet δ (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T K L' h' ((F.cut j₁ false)) (𝕍.middle.row) ((F.cut j₂ true)) ((area (A.locate G o (4*w)) d) r c) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) (Subtype.val : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) → X))))
local notation "𝘰₃" => (F₇.place 𝘏₁ ∘ 𝘯₉)
local notation "𝘰₄" => (F₇.place 𝘏₂ ∘ 𝘯₉)
local notation "𝘰₅" => ((fun j => F₇.words j ∘ 𝘑₇) ∘ 𝘯₉)
local notation "𝘰₆" => ((fun j => F₇.words j ∘ 𝘑₈) ∘ 𝘯₉)

variable {H₈ : ℝ} {r₈ : ℕ}

local notation "𝘲₀" => (Embedding.trans 𝘯₉ (Embedding.subtype (fun x => x ∈ 𝘧₅)))
local notation "𝘲₁" => (F₇.place 𝘏₃ ∘ 𝘯₉)
local notation "𝘲₂" => (arrival 𝘰₃ 𝘰₅ δ)
local notation "𝘲₃" => (arrival 𝘰₄ 𝘰₆ δ)
local notation "𝘲₆" => (fun i₉ => 𝘠₄ (𝘲₀ i₉) ∘ 𝘑₇)
local notation "𝘲₇" => (fun i₉ => 𝘠₄ (𝘲₀ i₉) ∘ 𝘑₈)
local notation "𝘲₈" => (fun i₉ => 𝘲₀ i₉ - dest δ (𝘲₆ i₉))

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

theorem rest_positions [Fintype C] (h : 𝘛₃) (hc : 𝘍₇) :
    𝘲₂ = 𝘰₄ ∧ 𝘲₃ = 𝘲₁ ∧ 𝘰₃ = 𝘲₈ ∧ 𝘰₄ = ⇑𝘲₀ ∧ 𝘰₅ = 𝘲₆ ∧ 𝘰₆ = 𝘲₇ := by
  obtain ⟨g₂,g₃,_⟩ := Run.serial A G 𝕍 ha h hc
  have hh : 𝘰₄ = ⇑𝘲₀ := funext fun _ => F₇.home (𝕍.clocks ha).2.1
  have he : 𝘰₅ = 𝘲₆ := funext fun j =>
    congrArg (fun w => w ∘ 𝘑₇) (F₇.read (j₀ := 𝘯₉ j)).symm
  have he' : 𝘰₆ = 𝘲₇ := funext fun j =>
    congrArg (fun w => w ∘ 𝘑₈) (F₇.read (j₀ := 𝘯₉ j)).symm
  have h₁ : 𝘲₂ = 𝘰₄ := funext fun _ => F₇.total g₂
  refine ⟨h₁,funext fun _ => F₇.total g₃,?_,hh,he,he'⟩
  rw [hh,he] at h₁
  exact funext fun j => eq_sub_iff_add_eq.mpr (congrFun h₁ j)

omit [Nonempty ↥𝘏₆] [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1400000 in
theorem rest_size [Fintype C] (h : 𝘛₃) :
    Fintype.card {j : ↥𝘧₅ // j.val ∉ E₉} ≤ 𝘍₂ := by
  refine le_trans (Fintype.card_le_of_injective 𝘯₉ (𝘯₉).injective) ?_
  rw [Fintype.card_coe]
  exact le_trans (card_le_card (show 𝘧₅ ⊆ 𝘏₉ from filter_subset ..))
    ((card_le_card (area_mono (by omega))).trans (A.area_budget (r := r) (m := m) o G h.mesh h.growth c))

end Atlas

end AH.Mosaic
