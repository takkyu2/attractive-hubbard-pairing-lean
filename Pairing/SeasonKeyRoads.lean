module

public import Pairing.SeasonKeyMap
public import Pairing.LensChecks
public import Pairing.PatchEnclose
import Mathlib.Tactic.Linarith

/-! # Road and observation tests for a table determined by the election -/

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

local notation "𝘦₀" => (F.portion (And.left (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₁" => (F.portion (And.right (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₂" => (Bin.indices (Trio.full 𝘦₀))
local notation "𝘦₃" => (Bin.indices (Trio.full 𝘦₁))
local notation "𝘦₄" => (F.bins ∘ 𝘑₇)
local notation "𝘦₅" => (F.bins ∘ 𝘑₈)

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}

variable {J₇ J₈ : Type}

local notation "𝘮₀" => (𝜋₅ ∘ p₉)
local notation "𝘮₁" => (Veil.route d 𝘮₀)

variable {C₇ : Finset C} {V₇ : X → Prop}

variable {H₈ : ℝ} {r₈ : ℕ}

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

variable [Fintype C] (h₉ : ((Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')))

variable {ε₉ : ℝ} {k₉ : ℕ}

open AH.Label
variable {E₉' : Type} [Fintype E₉'] {src₉ dst₉ : E₉' → C}
    {k₈ N₇ N₈ d₇ : ℕ} {u₇ : ℝ}

variable {f₈ : Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))}

open Pulse
variable {i₉ : κ₉}

local notation "𝙆₀" => (2*Rules.moves I m σ)
local notation "𝙆₁" => (2*r₈)
local notation "𝙆₂" => (3*budget 𝑑₄ w (B₉+𝙆₁))
local notation "𝙆₃" => (𝙆₂*𝙆₀+𝙆₂*𝙆₀)
local notation "𝙆₄" => (K+𝙆₃)
local notation "𝙆₅" => ((2:ℝ)^𝙆₃*𝘌₀)

variable {ϕ₉ : Z → Trio.Slot p₀} {u₉ : Word Z I}

variable {J₅ : ℕ} [NeZero J₅] {lot : Beacon.Bond m' X → Fin J₅}
    {q₅ q₆ : ℝ} {D₉ : ℕ} {ans : Beacon.Bond m' X → Prop}

variable {r₄ : κ₉ ≃ Ω₉} {T₄ : Record X (AH.side n')}

local notation "𝘱₀" => (reachSize σ D₈ H₈)
local notation "𝘱₃" => (𝘱₀ ≤ ((r₈*(4*w):ℕ):ℝ))
local notation "𝘱₅" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘱₆" => (𝘒₃ ∘ 𝘑₈)
local notation "𝘥₇" => (𝘥₅ 𝑓₉)
local notation "𝘥₈" => (𝘥₅ 𝑔₉)

variable {allow : X → X → Option Bool → Prop}

variable {H₀ : Header X n' m'} {U₀ : RawKey X n'} {G₀ : Finset X}

variable {r₉ : ℕ}
local notation "𝚆₉" => (keyZone 𝜋₅ d r₉ G₀)

local notation "𝚈₁" => (Set.range α₉,Set.range γ₉,T₄)
local notation "𝚈₂" => (ChartCover δ 𝒮₉ 𝒟₉ (blankRecord T) L' 𝘏₂ 𝑓₉ 𝑔₉ 𝘏₁ 𝘏₃ t U μ β 𝚈₁ 𝘑₇ 𝘑₈ 𝘦₂ 𝘦₃ 𝚆₉)
local notation "𝚈₃" => (keyFlux I 𝘏₁ 𝘏₃ 𝚈₁)
local notation "𝚈₄" => (fixedStock δ (blankRecord T) 𝘥₇ 𝘥₈ 𝚈₃ 𝚆₉)
local notation "𝚈₅" => (fixedMoves δ (blankRecord T) 𝘥₇ 𝘥₈ 𝚈₃ 𝚆₉)
local notation "𝚈₆" => (traceBits I T₄)

local notation "𝚉₆" => (fun j => α₉ j ∈ G₀)
local notation "𝚉₇" => (fun j => γ₉ j ∈ G₀)
local notation "𝚉₉" => (𝘱₀ ≤ ((r₉*(4*w):ℕ):ℝ))

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
variable {e₇ : Ω₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝙆₆" => (𝜋₅ ∘ α₉)
local notation "𝘸₂" => ((((2*w₈+4)*(4*w):ℕ):ℝ)+σ ≤ D₈*σ)

local notation "𝚊₃" => (SiteLens G 𝘦₄ 𝘱₅ 𝘦₂ (blankRecord T) 𝚈₆ 𝜋₅ 𝘮₁ 𝙆₆ 𝙆₁ 𝙆₀ 𝙆₄ L' 𝘍₂ h' t U β ν η 𝙆₅ m σ D₈ H₈)
local notation "𝚊₄" => (SiteLens G 𝘦₅ 𝘱₆ 𝘦₃ (blankRecord T) 𝚈₆ 𝜋₅ 𝘮₁ 𝙆₆ 𝙆₁ 𝙆₀ 𝙆₄ L' 𝘍₂ h' t U β ν η 𝙆₅ m σ D₈ H₈)
local notation "𝚊₆" => (fun j => 𝚊₃ (α₉ j) (e₈ j))
local notation "𝚊₇" => (fun j => 𝚊₄ (γ₉ j) (e₇ j))

local notation "𝚋₁" => (A.keyRules (T := T) (T₄ := T₄) (α₉ := α₉) (γ₉ := γ₉) (p₉ := p₉) (G₀ := G₀) (w₈ := w₈) (r₈ := r₈) (r₉ := r₉) o G 𝕍 ha h₉ e₈ e₇)
local notation "𝚋₄" => (RoadTests 𝚋₁ (blankRecord T) 𝘦₂ 𝘦₃ L' 𝚈₆ 𝚈₅ 𝚆₉ σ D₈ H₈)
local notation "𝚋₅" => (LensPlan 𝚋₁ (blankRecord T) 𝘦₂ 𝘦₃ L' 𝚈₆ 𝚈₅ 𝚆₉ 𝚈₄ 𝜋₅ r₈ 𝙆₄ 𝘍₂ h' t U β η 𝙆₅ m σ D₈ H₈)

omit [NeZero (cell K₃ ν)] [Fintype κ₉] [Fintype Ω₉] in
set_option maxHeartbeats 2200000 in
theorem key_roads (hv : 𝚈₂) (hx : ∀ i, 𝚉₆ i) (hy : ∀ j, 𝚉₇ j)
    (hD : 0 ≤ D₈) (hz : 𝚉₉) : 𝚋₄ := by
  obtain ⟨_,hf,hg⟩ := hv.roads
  obtain ⟨ha',hb'⟩ := Run.positive_halves A G 𝕍 ha h₉
  refine ⟨hv.simple,hv.early,hv.late,hv.lo.disjoint hv.hi,?_,rfl,rfl,hf,hg,?_,?_,ha',hb',
    mul_nonneg hD (by linarith only [h₉.season.large])⟩
  · intro τ y q hp
    obtain ⟨p,hp'⟩ := (hv.clock.pin I τ y).mp ⟨q,hp⟩
    exact pinned_trace.physical _ _ _ hp'
  · exact fun j _ hu => ⟨_,hx j,A.coarse G o h₉.mesh hu hz⟩
  exact fun j _ hu => ⟨_,hy j,A.coarse G o h₉.mesh hu hz⟩

omit [NeZero (cell K₃ ν)] [Fintype Ω₉] in
set_option maxHeartbeats 3100000 in
theorem key_plan (hv : 𝚈₂) (hx : ∀ i, 𝚉₆ i) (hy : ∀ j, 𝚉₇ j)
    (hD : 0 ≤ D₈) (hH : 0 ≤ H₈) (he : 𝘸₂) (hh : 𝘱₃) (hz : 𝚉₉)
    (hu : ∀ i, 𝚊₆ i) (hw : ∀ j, 𝚊₇ j) : 𝚋₅ := by
  obtain ⟨_,h₁,_,h₂,_⟩ := A.periods_run G 𝕍 ha h₉
  exact ⟨A.key_roads o G 𝕍 ha h₉ hv hx hy hD hz,A.key_map o G 𝕍 ha h₉ hD hH he hh,
    fun i _ => ⟨rfl,hu i⟩,fun _ l => ⟨rfl,hw l.y⟩,fun _ hz' => hv.enclosed hz',
    h₉.gap,h₁,h₂,fun _ => rfl,fun _ => rfl⟩

end Atlas

end AH.Mosaic
