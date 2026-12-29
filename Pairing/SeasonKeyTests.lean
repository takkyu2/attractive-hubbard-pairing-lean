module

public import Pairing.SeasonKeyRoads
public import Pairing.EndpointFaces
import Mathlib.Tactic.NormNum

/-! # Checks on every nonzero row and agreement with the endpoint test -/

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

local notation "𝘙₆" => (allowance 1 r)

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}
local notation "𝘚₀" => (Thinning.limit 𝘙₆ H)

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

local notation "𝘱₅" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘱₆" => (𝘒₃ ∘ 𝘑₈)
local notation "𝘥₇" => (𝘥₅ 𝑓₉)
local notation "𝘥₈" => (𝘥₅ 𝑔₉)

variable {allow : X → X → Option Bool → Prop}

variable {H₀ : Header X n' m'} {U₀ : RawKey X n'} {G₀ : Finset X}
local notation "𝚂₇" => (endpointJudge (m := m') G 𝘦₄ 𝘦₅ 𝘦₂ 𝘦₃ p₉ 𝘱₅ 𝘱₆ t β h' 𝜋₅ d w₈ 𝘚₀ (α₇ χ₇) m σ D₈ H₈ η)

variable {r₉ : ℕ}
local notation "𝚆₉" => (keyZone 𝜋₅ d r₉ G₀)

local notation "𝚈₁" => (Set.range α₉,Set.range γ₉,T₄)
local notation "𝚈₂" => (ChartCover δ 𝒮₉ 𝒟₉ (blankRecord T) L' 𝘏₂ 𝑓₉ 𝑔₉ 𝘏₁ 𝘏₃ t U μ β 𝚈₁ 𝘑₇ 𝘑₈ 𝘦₂ 𝘦₃ 𝚆₉)
local notation "𝚈₃" => (keyFlux I 𝘏₁ 𝘏₃ 𝚈₁)
local notation "𝚈₄" => (fixedStock δ (blankRecord T) 𝘥₇ 𝘥₈ 𝚈₃ 𝚆₉)
local notation "𝚈₅" => (fixedMoves δ (blankRecord T) 𝘥₇ 𝘥₈ 𝚈₃ 𝚆₉)
local notation "𝚈₆" => (traceBits I T₄)
local notation "𝚈₇" => (Road δ (blankRecord T) 𝘦₄ 𝚈₆ 𝚈₅ 𝚆₉)
local notation "𝚈₈" => (Road δ (blankRecord T) 𝘦₅ 𝚈₆ 𝚈₅ 𝚆₉)

local notation "𝚉₆" => (fun j => α₉ j ∈ G₀)
local notation "𝚉₇" => (fun j => γ₉ j ∈ G₀)
local notation "𝚉₈" => (fun b => p₉ b ∈ G₀)

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
variable {e₇ : Ω₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

local notation "𝚋₁" => (A.keyRules (T := T) (T₄ := T₄) (α₉ := α₉) (γ₉ := γ₉) (p₉ := p₉) (G₀ := G₀) (w₈ := w₈) (r₈ := r₈) (r₉ := r₉) o G 𝕍 ha h₉ e₈ e₇)
local notation "𝚋₃" => (Rules.table 𝚋₁ m σ D₈ H₈ η)
local notation "𝚋₄" => (RoadTests 𝚋₁ (blankRecord T) 𝘦₂ 𝘦₃ L' 𝚈₆ 𝚈₅ 𝚆₉ σ D₈ H₈)
local notation "𝚋₅" => (LensPlan 𝚋₁ (blankRecord T) 𝘦₂ 𝘦₃ L' 𝚈₆ 𝚈₅ 𝚆₉ 𝚈₄ 𝜋₅ r₈ 𝙆₄ 𝘍₂ h' t U β η 𝙆₅ m σ D₈ H₈)
local notation "𝚋₆" => (CheckedFields 𝚋₃ (blankRecord T) 𝘦₂ 𝘦₃ 𝚈₆ 𝜋₅ 𝘮₁ 𝙆₁ 𝙆₀ 𝙆₄ L' 𝘍₂ t U β η 𝙆₅)
local notation "𝚋₇" => (ChecksOn 𝚋₃ (blankRecord T) 𝘦₂ 𝘦₃ L' 𝘦₆ 𝘥₉ 𝘦₇ 𝚈₇ 𝚈₈ 𝚈₄ 𝚈₅)
local notation "𝚋₈" => (fun P => 𝚋₇ P 𝚈₆ t U μ β η)

local notation "𝚌₀" => (fun b => ¬Photo.adjacent δ (p₉ (!b)) (p₉ b))
local notation "𝚌₁" => (12/(dilate t U)^99 ≤ 1)
local notation "𝚌₂" => (endpointPermit 𝜋₅ d p₉ w₈ 𝘚₀ (α₇ χ₇) H₀)
local notation "𝚌₃" => (fullMenu 𝘦₄ 𝘦₅ 𝘦₂ 𝘦₃ (blankRecord T) p₉ 𝘱₅ 𝘱₆ t β h' 𝚌₂)
local notation "𝚌₄" => (RouteMenu.Matches 𝚌₃ 𝚋₁ m σ D₈ H₈ η)
local notation "𝚌₅" => (𝚂₇ H₀ = RouteMenu.issued 𝚌₃ G m σ D₈ H₈ η)

variable {G₁ : Finset X}
local notation "𝚎₀" => (selectRaw 𝘦₄ 𝘦₅ δ p₉ (Prod.fst H₀) (𝚂₇ H₀) G₁ none T = 𝚈₁)
local notation "𝚎₁" => (Prod.fst H₀ = blankRecord T)

omit [NeZero J₅] [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 3800000 in
theorem key_tests (hc : 𝘍₇) (he : 𝚎₁) (hk : 𝚎₀) (hv : 𝚈₂) (hl : 𝚋₅)
    (hx : Injective α₉) (hy : Injective γ₉) (h₁ : ∀ i, 𝚉₆ i) (h₂ : ∀ j, 𝚉₇ j)
    (h₃ : ∀ b, 𝚉₈ b) (hs : ∀ b, 𝚌₀ b) :
    (𝚋₄ ∧ 𝚋₆ ∧ 𝚌₄ ∧ 𝚌₅ ∧ (∃ P, 𝚋₈ P)) := by
  have hq (x) (hu : x ∈ G₀) : 𝚆₉ x := keyZone.center A.measure hu
  obtain ⟨P,hP,hF,hI⟩ := hv.foundation (mid := p₉) hx hy
    ⟨fun i => hq _ (h₁ i),fun j => hq _ (h₂ j),fun b => hq _ (h₃ (!b)),fun b => hq _ (h₃ b)⟩
  have hT : sameClock T H₀.1 := by rw [he]; exact clock_blank
  refine ⟨hl.roads,lens_fields hl,lens_calibrated hl (endpointJudge.permit hT hk),
    ?_,P,?_⟩
  · unfold endpointJudge
    rw [he]
  have h₅ := hc.bounds
  have h₆ : 1 ≤ dilate t U := le_trans (by norm_num) h₅.hy
  have h₇ : 𝚌₁ := (div_le_one (pow_pos (zero_lt_one.trans_le h₆) 99)).mpr
    ((le_trans (by norm_num) h₅.hy).trans (le_self_pow₀ h₆ (by decide)))
  exact lens_checks hl hP hv.roads.1 hF hI hs h₅.ht h₅.hu h₅.hβ hc.accuracy hc.small h₇

end Atlas

end AH.Mosaic
