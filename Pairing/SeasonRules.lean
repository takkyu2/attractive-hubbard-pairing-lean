module

public import Pairing.SeasonCorridor
public import Pairing.SeasonSide
public import Pairing.SeasonShort
public import Pairing.CorridorMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical scan choices at the two ends of each allowed route -/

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

open Wick.Clock Collection

variable {b₀ K₀ : ℕ}

open Filter Topology
variable {A' q' W' : ℕ} {ξ : ℝ}

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)
local notation "𝘍₂" => (budget 𝑑₄ w B₉)

variable {N : ℕ}

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row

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

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₂" => (staticPool δ 𝒮₉ 𝒟₉ T L' 𝘏₂ (joinedBand 𝘦₂ 𝘦₃) E₉)

variable {J₇ J₈ : Type}

local notation "𝘭₁" => (Fin 𝘍₂)

local notation "𝘮₀" => (𝜋₅ ∘ p₉)
local notation "𝘮₁" => (Veil.route d 𝘮₀)

variable {C₇ : Finset C} {V₇ : X → Prop}
local notation "𝘯₄" => (fun y₇ => ∃ c₇ ∈ C₇, deepSite δ (𝑎₅ r c₇) y₇)
local notation "𝘯₅" => (mute δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ E₉)
local notation "𝘯₆" => (Road δ T 𝘦₄ 𝘯₅ 𝘪₂ 𝘯₄)
local notation "𝘯₇" => (Road δ T 𝘦₅ 𝘯₅ 𝘪₂ 𝘯₄)

variable {H₈ : ℝ} {r₈ : ℕ}
local notation "𝘱₅" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘱₆" => (𝘒₃ ∘ 𝘑₈)

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝘷₀" => (Rules G 𝘦₄ 𝘦₅ κ₉ Ω₉ 𝘭₁ 𝘭₁ C)
local notation "𝘷₁" => (Table.Cells.mk (𝜋₅ ∘ α₉) (𝜋₅ ∘ γ₉) 𝘮₀ d 1 w₈)
local notation "𝘷₄" => (4*r₈+1)
local notation "𝘷₅" => (r₉.symm a₉.y)
local notation "𝘷₆" => (fun j => 𝜋₅ (γ₉ (r₉ j)) = c₉ j)
local notation "𝘷₇" => (fun j => α₉ j ∈ 𝑎₅ 1 (c₉ j))
local notation "𝘷₈" => (fun j x₉ => x₉ ∈ 𝑎₅ 2 (c₉ j))
local notation "𝘷₉" => (Table.Cells.permit 𝘷₁ j₉ a₉)

variable [Fintype C]

def booths (h : 𝘛₃) (e₈ : κ₉ → 𝘭₁ ↪ X) (r₉ : κ₉ ≃ Ω₉) : 𝘷₀ where
  x := α₉
  y := γ₉
  mid := p₉
  u := 𝘱₅
  u' := 𝘱₆
  early := 𝘯₆
  late := 𝘯₇
  ν := ν
  time _ := Run.physical_ticks (F := F) A G h _
  time' _ := Run.physical_ticks (F := F) A G h _
  a j _ := scanDial (e₈ j) 𝘦₂ T t β h'
  a' _ l := scanDial (e₈ (r₉.symm l.y)) 𝘦₃ T t β h'
  board := 𝘷₁
  dist := 𝘮₁
  metric := A.measure.route 𝘮₀
  reach := 𝘷₄

omit [Fintype I] [Fintype C] [Fintype κ₉] [Fintype Ω₉] [NeZero (cell K₃ ν)] [NeZero w] in
theorem open_cells (hy : ∀ j, 𝘷₆ j) (hx : 𝘷₇ j₉) (hp : 𝘷₉)
    (b : Bool) (hb : a₉.s = some b) :
    𝘷₈ j₉ (p₉ b) ∧ 𝘷₈ 𝘷₅ (p₉ (!b)) := by
  unfold Table.Cells.permit at hp
  rw [hb] at hp
  have h₀ : d (𝜋₅ (α₉ j₉)) (𝜋₅ (p₉ b)) ≤ 1 := hp.1
  have h₁ : 𝜋₅ (p₉ (!b)) = 𝜋₅ (γ₉ a₉.y) := hp.2
  have h₂ := hy 𝘷₅
  dsimp only at h₂
  rw [Equiv.apply_symm_apply] at h₂
  refine ⟨in_area.mpr ((A.measure.tri _ _ _).trans
    (Nat.add_le_add ((A.measure.symm ..).trans_le h₀) (in_area.mp hx))),in_area.mpr ?_⟩
  rw [h₁,h₂,A.measure.self]
  omega

end Atlas

end AH.Mosaic
