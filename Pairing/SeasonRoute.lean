module

public import Pairing.SeasonShort
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both ports and their halos are protected for the contracted geography -/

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

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face
local notation "𝘕₉" => (A.vertex G o (4*w))

variable [NeZero (cell K₃ ν)]

local notation "𝘙₁" => (inbound G 𝘕₉ w 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ (𝑎₅ (r+pad m)) (𝑎₅ B₉) 𝘑₆ (b₄*σ))
local notation "𝘙₂" => (rideEnd δ 𝒮₉ 𝒟₉ L' 𝘏₁ 𝘏₃)
local notation "𝘙₃" => (admitted δ 𝒮₉ 𝒟₉ L' 𝘏₁ 𝘏₃ 𝜋₅ 𝘙₁)
local notation "𝘙₄" => (origins I 𝜋₅ d r 𝘏₁ 𝘙₂ 𝘙₃)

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
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}
local notation "𝘨₄" => (α₉ j₉)

local notation "𝘨₆" => (fun c₇ => c₇ ∉ 𝘏₄ T ∧ c₇ ∉ 𝘤₇ T)

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}
local notation "𝘩₀" => (stripTimes m' k' (Fin.val 𝘏₁) (Fin.val 𝘏₃))
local notation "𝘩₁" => (stripTimes m' k' ℱ₉ ℛ₉)
local notation "𝘩₂" => (6*r₇+4100 ≤ pad m)
local notation "𝘩₃" => (3*r₇+4096)
local notation "𝘩₄" => (Dates X I 𝘦₂ 𝘦₃ 𝘦₆ 𝘥₉ 𝘦₇ 𝘩₀ k')
local notation "𝘩₆" => (bandOf m' k')
local notation "𝘩₈" => (AH.rad (𝘩₆ τ₇-v₇) < 4096)

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₂" => (staticPool δ 𝒮₉ 𝒟₉ T L' 𝘏₂ (joinedBand 𝘦₂ 𝘦₃) E₉)
local notation "𝘪₃" => (fun j => α₉ j ∈ 𝘙₄ T (c₉ j))
local notation "𝘪₆" => (𝘩₆ 𝘥₉)
local notation "𝘪₇" => (fun b => (𝘪₆,p₉ b))
local notation "𝘪₉" => (𝘌₂*3)

variable {J₇ J₈ : Type}
variable {M₇ : ((Table δ ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))))) κ₉ Ω₉ J₇ J₈))}
local notation "𝘫₁" => (dilate t U)
local notation "𝘫₂" => (Pricing.root 𝘫₁)
local notation "𝘫₇" => (fun j => 𝘨₆ (c₉ j))

variable (g₉ : ((Convoy δ (F.full.indices) (F.bins) T L' (𝕍.middle.row) (𝕍.start.row) (𝕍.finish.row) ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Bin.indices (Trio.full ((F.portion (And.left (Trio.Views.lengths ha 𝕍))))))) ((Bin.indices (Trio.full ((F.portion (And.right (Trio.Views.lengths ha 𝕍))))))) t U μ β α₉ γ₉ p₉ r₉)))

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

local notation "𝘮₀" => (𝜋₅ ∘ p₉)
local notation "𝘮₁" => (Veil.route d 𝘮₀)
local notation "𝘮₂" => (fun x₇ => ∃ j : κ₉, 𝘮₁ (𝜋₅ (α₉ j)) (𝜋₅ x₇) ≤ 𝘩₃)
local notation "𝘮₃" => (closeStock δ 𝒮₉ 𝒟₉ T L' t U μ β 𝘮₂)
local notation "𝘮₇" => (fun b => 𝘨₆ (𝘮₀ b))
local notation "𝘮₈" => (3*𝘍₂)
local notation "𝘯₀" => (Yard M₇ T 𝘦₂ 𝘦₃ L' 𝘦₆ 𝘥₉ 𝘦₇ 𝘮₃ 𝘪₂ t U μ β η 𝜋₅ 𝘮₁ r₇ 𝘩₃ 𝘪₉ 𝘮₈ 𝘪₇ 𝘩₀ 𝘩₁ 𝒮₉ k' 𝘫₂ 𝘌₀)
local notation "𝘯₁" => ((𝘌₁:ℝ)*(3*𝘍₂) ≤ 𝘫₁)

omit [Fintype κ₉] [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1600000 in
theorem routed_buffer [Fintype C] (h : 𝘛₃) (hf : 𝘐₇) (hc : 𝘍₇) (ht : ∀ j, 𝘫₇ j) (hp : ∀ b, 𝘮₇ b)
    (hr : 𝘩₂) (hx : ∀ j, 𝘪₃ j) (hy : 𝘮₁ (𝜋₅ 𝘨₄) (𝜋₅ y) ≤ 𝘩₃)
    (hj : v₇ ∈ 𝘩₀) (hd : 𝘩₈) : Pulse.through 𝘮₃ (τ₇,y) := by
  refine closeStock.through ?_ ⟨j₉,hy⟩
  rcases min_le_iff.mp hy with he|he
  · exact A.buffered o G 𝕍 ha h hf hc (ht j₉) hr (hx j₉) he hj hd
  have hh : Veil.port d 𝘮₀ (𝜋₅ y) ≤ 𝘩₃ := (Nat.le_add_left ..).trans he
  have h₀ : ∃ b, d (𝜋₅ y) (𝘮₀ b) ≤ 𝘩₃ := by
    rcases min_le_iff.mp hh with h'|h'
    · exact ⟨false,h'⟩
    exact ⟨true,h'⟩
  obtain ⟨b,hb⟩ := h₀
  have hz := Run.halo A G 𝕍 ha h hf hj hd
  exact A.through_at o G 𝕍 ha h hf hc (hp b).1 (hp b).2
    (in_area.mpr (hb.trans (by omega))) hz.1 hz.2

omit [Fintype κ₉] [Fintype Ω₉] [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 2200000 in
theorem routed_yard [Fintype C] (h : 𝘛₃) (hf : 𝘐₇) (hc : 𝘍₇)
    (ht : ∀ j, 𝘫₇ j) (hx : ∀ j, 𝘪₃ j)
    (hr : 𝘩₂) (hpos : 1 ≤ r₇) (hp : ∀ b, 𝘮₇ b)
    (he : M₇.x = α₉) (hn : M₇.ν = ν)
    (hη : 12*η ≤ 1) (height : 256 ≤ 𝘫₂) (hcost : 𝘯₁) :
    𝘯₀ := by
  have hb := hc.bounds
  have hl : 0 < a' := by rw [h.season.scale]; exact (Trio.span_units h.season.large).1
  have hd : 𝘩₄ := 𝕍.dates ha hl
  obtain ⟨hi,hk⟩ := A.idle_ends o G 𝕍 hc (hp false).1
  refine ⟨hb.hI,hn.symm ▸ hb.hn,hn.symm ▸ hb.hv,by rw [hn]; exact hb.hμ,hb.hy,height,
    Pricing.root_eq (by linarith only [hb.hy]),hb.hw,hb.he₀,hb.he,hb.hk,hη,hk,hd,hi,
    (fun b => Veil.pins 𝘮₀ A.measure b (!b)),fun _ => hd.middle,by omega,hpos,?_,?_,fun _ hu => ha.full_labels hu,hb.hS,?_,?_,?_⟩
  · intro j u hu hv
    rw [he] at hu
    obtain ⟨v',hv',hy⟩ := hv
    exact A.routed_buffer o G 𝕍 ha h hf hc ht hp hr hx hu hv' hy
  · intro s hs' u hu
    exact guardStock.inside (closeStock.sub hs') hu
  · intro j
    exact A.routed_size o G h hr _
  · intro x'
    exact (staticPool.visits _).trans (by rw [Trio.slots_count,ha.total])
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ha.band_count) (Nat.cast_nonneg _)).trans (by push_cast; exact hcost)

end Atlas

end AH.Mosaic
