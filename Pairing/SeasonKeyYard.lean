module

public import Pairing.SeasonKeyTests
public import Pairing.SeasonRoute
public import Pairing.BlankGuard
import Mathlib.Tactic.Linarith

/-! # Influence windows for the terminal table with two identified ports -/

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
local notation "𝘌₂" => (Trio.periods A' q')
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
local notation "𝘎₉" => Parcel.blot δ (𝑎₅ B₉) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved 𝘎₄ 𝘎₀
local notation "𝘏₀" => (fun s₇ T₇ x₇ => obstruction 𝘎₉ T₇ x₇ ∨ escape I (𝑎₅ r) (𝑎₅ (r+pad m)) (𝑎₅ B₉) F j₁ j₂ s₇ L' T₇ x₇)
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row
local notation "𝘏₄" => tripleSet (𝘏₀ 𝘏₁) (𝘏₀ 𝘏₂) (𝘏₀ 𝘏₃)

local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')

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
local notation "𝘦₆" => (𝘥₅ 𝘏₁)
local notation "𝘦₇" => (𝘥₅ 𝘏₃)

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}
local notation "𝘩₀" => (stripTimes m' k' (Fin.val 𝘏₁) (Fin.val 𝘏₃))
local notation "𝘩₁" => (stripTimes m' k' ℱ₉ ℛ₉)
local notation "𝘩₃" => (3*r₇+4096)
local notation "𝘩₆" => (bandOf m' k')

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₆" => (𝘩₆ 𝘥₉)
local notation "𝘪₇" => (fun b => (𝘪₆,p₉ b))
local notation "𝘪₉" => (𝘌₂*3)

variable {J₇ J₈ : Type}
local notation "𝘫₁" => (dilate t U)
local notation "𝘫₂" => (Pricing.root 𝘫₁)

local notation "𝘮₀" => (𝜋₅ ∘ p₉)
local notation "𝘮₁" => (Veil.route d 𝘮₀)
local notation "𝘮₈" => (3*𝘍₂)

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

variable {ϕ₉ : Z → Trio.Slot p₀} {u₉ : Word Z I}

variable {J₅ : ℕ} [NeZero J₅] {lot : Beacon.Bond m' X → Fin J₅}
    {q₅ q₆ : ℝ} {D₉ : ℕ} {ans : Beacon.Bond m' X → Prop}

variable {r₄ : κ₉ ≃ Ω₉} {T₄ : Record X (AH.side n')}

local notation "𝘐₈" => (c ∉ 𝘏₄ T)

local notation "𝘥₇" => (𝘥₅ 𝑓₉)
local notation "𝘥₈" => (𝘥₅ 𝑔₉)
local notation "𝘩₂" => (6*r₇+4100 ≤ pad m)

variable {allow : X → X → Option Bool → Prop}

variable {H₀ : Header X n' m'} {U₀ : RawKey X n'} {G₀ : Finset X}

variable {r₉ : ℕ}
local notation "𝚆₉" => (keyZone 𝜋₅ d r₉ G₀)

local notation "𝚈₁" => (Set.range α₉,Set.range γ₉,T₄)
local notation "𝚈₂" => (ChartCover δ 𝒮₉ 𝒟₉ (blankRecord T) L' 𝘏₂ 𝑓₉ 𝑔₉ 𝘏₁ 𝘏₃ t U μ β 𝚈₁ 𝘑₇ 𝘑₈ 𝘦₂ 𝘦₃ 𝚆₉)
local notation "𝚈₃" => (keyFlux I 𝘏₁ 𝘏₃ 𝚈₁)
local notation "𝚈₄" => (fixedStock δ (blankRecord T) 𝘥₇ 𝘥₈ 𝚈₃ 𝚆₉)
local notation "𝚈₅" => (fixedMoves δ (blankRecord T) 𝘥₇ 𝘥₈ 𝚈₃ 𝚆₉)

local notation "𝚉₆" => (fun j => α₉ j ∈ G₀)
local notation "𝚉₈" => (fun b => p₉ b ∈ G₀)

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
variable {e₇ : Ω₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

local notation "𝚋₁" => (A.keyRules (T := T) (T₄ := T₄) (α₉ := α₉) (γ₉ := γ₉) (p₉ := p₉) (G₀ := G₀) (w₈ := w₈) (r₈ := r₈) (r₉ := r₉) o G 𝕍 ha h₉ e₈ e₇)
local notation "𝚋₃" => (Rules.table 𝚋₁ m σ D₈ H₈ η)

local notation "𝚍₀" => (Dates X I 𝘦₂ 𝘦₃ 𝘦₆ 𝘥₉ 𝘦₇ 𝘩₀ k')
local notation "𝚍₁" => ((𝘌₁:ℝ)*(3*𝘍₂) ≤ 𝘫₁)
local notation "𝚍₂" => (Yard 𝚋₃ (blankRecord T) 𝘦₂ 𝘦₃ L' 𝘦₆ 𝘥₉ 𝘦₇ 𝚈₄ 𝚈₅ t U μ β η 𝜋₅ 𝘮₁ r₇ 𝘩₃ 𝘪₉ 𝘮₈ 𝘪₇ 𝘩₀ 𝘩₁ 𝒮₉ k' 𝘫₂ 𝘌₀)
local notation "𝚍₃" => (𝘩₃ ≤ r₉)
local notation "𝚍₄" => (fun j y => 𝘮₁ (𝜋₅ (α₉ j)) (𝜋₅ y) ≤ 𝘩₃)

variable {G₁ : Finset X}

omit [Fintype X] [Fintype I] [NeZero w] [NeZero (cell K₃ ν)] [Fintype κ₉] [Fintype Ω₉] [Fintype C] in
theorem near_key (hx : 𝚉₆ j₉) (hp : ∀ b, 𝚉₈ b) (hh : 𝚍₃) (hy : 𝚍₄ j₉ y) : 𝚆₉ y := by
  rcases min_le_iff.mp hy with he|he
  · exact ⟨_,hx,he.trans hh⟩
  have h : Veil.port d 𝘮₀ (𝜋₅ y) ≤ 𝘩₃ := (Nat.le_add_left ..).trans he
  rcases min_le_iff.mp h with h'|h'
  · exact ⟨_,hp false,(A.measure.symm ..).trans_le (h'.trans hh)⟩
  exact ⟨_,hp true,(A.measure.symm ..).trans_le (h'.trans hh)⟩

omit [Fintype κ₉] [Fintype Ω₉] [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 3200000 in
theorem key_yard (hf : 𝘐₇) (hc : 𝘍₇) (ht' : 𝘐₈) (hv : 𝚈₂)
    (hr : 𝘩₂) (hpos : 1 ≤ r₇) (h₁ : ∀ i, 𝚉₆ i) (h₃ : ∀ b, 𝚉₈ b) (hh : 𝚍₃)
    (hη : 12*η ≤ 1) (height : 256 ≤ 𝘫₂) (hcost : 𝚍₁) : 𝚍₂ := by
  have hb := hc.bounds
  have hl : 0 < a' := by rw [h₉.season.scale]; exact (Trio.span_units h₉.season.large).1
  have hd : 𝚍₀ := 𝕍.dates ha hl
  obtain ⟨hi,hk'⟩ := A.idle_ends o G 𝕍 hc ht'
  refine ⟨hb.hI,hb.hn,hb.hv,hb.hμ,hb.hy,height,
    Pricing.root_eq (by linarith only [hb.hy]),hb.hw,hb.he₀,hb.he,hb.hk,hη,?_,hd,
    idle_transport clock_blank hi,(fun b => Veil.pins 𝘮₀ A.measure b (!b)),
    fun _ => hd.middle,by omega,hpos,?_,?_,fun _ hu => ha.full_labels hu,hb.hS,?_,?_,?_⟩
  · rw [← occupied_clock clock_blank]
    exact hk'
  · intro j u hu hv'
    obtain ⟨v',hv',hy⟩ := hv'
    have hz := Run.halo A G 𝕍 ha h₉ hf hv' hy
    exact hv.scans.through (A.near_key o G (h₁ j) h₃ hh hu) hz.1 hz.2
  · exact fun _ hs _ hu => hv.scans.inside hs hu
  · exact fun _ => A.routed_size o G h₉ hr _
  · intro x'
    exact (hv.scans.visits _).trans (by rw [Trio.slots_count,ha.total])
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ha.band_count) (Nat.cast_nonneg _)).trans (by push_cast; exact hcost)

end Atlas

end AH.Mosaic
