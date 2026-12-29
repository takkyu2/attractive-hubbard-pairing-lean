module

public import Pairing.SeasonFund
public import Pairing.SeasonCover
public import Pairing.SeasonKeyLens
public import Pairing.SeasonKeyTests
public import Pairing.SeasonKeyYard

/-! # Construct the tests, reference and charges for an arbitrary indexed key -/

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

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)
local notation "𝘍₂" => (budget 𝑑₄ w B₉)

variable {N : ℕ}
local notation "𝘎₀" => (fun x => rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B₉ x))

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘎₄" => (𝕍.rows V₆)
local notation "𝘎₉" => Parcel.blot δ (𝑎₅ B₉) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved 𝘎₄ 𝘎₀
local notation "𝘏₀" => (fun s₇ T₇ x₇ => obstruction 𝘎₉ T₇ x₇ ∨ escape I (𝑎₅ r) (𝑎₅ (r+pad m)) (𝑎₅ B₉) F j₁ j₂ s₇ L' T₇ x₇)
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row
local notation "𝘏₄" => tripleSet (𝘏₀ 𝘏₁) (𝘏₀ 𝘏₂) (𝘏₀ 𝘏₃)

local notation "𝘑₀" => (F.bins (𝕍.start.post,some false))
local notation "𝘑₁" => (F.bins (𝕍.middle.post,some false))
local notation "𝘑₂" => (F.bins (𝕍.finish.post,some false))

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)
local notation "𝘑₉" => (Heat.Windows.afterView 𝘑₆)
local notation "𝘒₀" => (Trio.Slot (a'*q'))
local notation "𝘒₁" => (fun j => Bin.first (F.bins (𝘑₇ j)))
local notation "𝘒₂" => (fun j => Bin.first (F.bins (𝘑₈ j)))
local notation "𝘒₃" => (Heat.ticks 𝒟₉ τ₆)
local notation "𝘓₀" => (fun j : Word (𝘒₀ ⊕ 𝘒₀) I => shortTrip 𝘒₁ (b₄*σ) (j ∘ Sum.inl) ∧ shortTrip 𝘒₂ (b₄*σ) (j ∘ Sum.inr))

variable {ℓ₄ : ℕ} {κ₄ : ℝ}
local notation "𝘓₆" => (fun c₉ => flagged 𝘑₉ (Parcel.home (𝑎₅ B₉ c₉)) δ (fun _ => ()) () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ (𝑎₅ (r+pad m) c₉) (fun j _ => ¬(𝘓₀ j ∧ True)))

open Thinning
local notation "𝘔₈" => (pool I K₃ ν)
local notation "𝘔₉" => (⌈𝘔₈⌉₊)
local notation "𝘕₇" => (fun T₇ c₉ => c₉ ∉ 𝘏₄ T₇ ∧ 𝘔₉ ≤ Finset.card (Finset.filter (fun x₇ => x₇ ∈ 𝑎₅ r c₉ ∧ 𝘓₆ c₉ x₇ T₇) (𝑎₅ 0 c₉)))

open Census.Face
local notation "𝘕₈" => (fun T₇ => combineSets (𝘏₄ T₇) (flaggedSet 𝘕₇ T₇))
local notation "𝘕₉" => (A.vertex G o (4*w))

variable [NeZero (cell K₃ ν)]
local notation "𝘖₈" => alarm G 𝜋₅ d (r+1) K₃ ν 𝘑₀ 𝘏₁ true
local notation "𝘖₉" => alarm G 𝜋₅ d (r+1) K₃ ν 𝘑₂ 𝘏₃ false
local notation "𝘗₀" => (fun T₇ => combineSets (𝘖₈ T₇) (𝘖₉ T₇))
local notation "𝘗₁" => (fun T₇ => combineSets (𝘗₀ T₇) (𝘕₈ T₇))

local notation "𝘙₁" => (inbound G 𝘕₉ w 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ (𝑎₅ (r+pad m)) (𝑎₅ B₉) 𝘑₆ (b₄*σ))
local notation "𝘙₂" => (rideEnd δ 𝒮₉ 𝒟₉ L' 𝘏₁ 𝘏₃)
local notation "𝘙₃" => (admitted δ 𝒮₉ 𝒟₉ L' 𝘏₁ 𝘏₃ 𝜋₅ 𝘙₁)
local notation "𝘙₄" => (origins I 𝜋₅ d r 𝘏₁ 𝘙₂ 𝘙₃)
local notation "𝘙₅" => (occupied I 𝘏₁)

local notation "𝘙₆" => (allowance 1 r)

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}
local notation "𝘚₀" => (Thinning.limit 𝘙₆ H)
local notation "𝘚₁" => (Thinning.scarce 𝜋₅ 𝘙₅ 𝘙₄ H 𝘚₀ α₇)
local notation "𝘚₂" => (fun r₇ => combineSets (𝘗₁ (Prod.fst r₇)) (𝘚₁ r₇))

variable {kind : CheckKind} {E₇ : ℝ} {P₇ : C → Finset X}

variable {D₈ : ℝ} {u₈ : ℕ}

local notation "𝘝₆" => (stableTrip m σ 𝘒₁ (𝘒₃ ∘ 𝘑₇) (I := I))
local notation "𝘝₇" => (stableTrip m σ 𝘒₂ (𝘒₃ ∘ 𝘑₈) (I := I))

variable {p₈ : ℝ}

local notation "𝘟₁" => (fun z₉ => A.issues o G 𝕍 ha (r := r) (m := m) (w := w) (i := i) (t := t) (U := U) (μ := μ) (β := β) (η := η) (L' := L') (h' := h') (σ := σ) (P₇ := P₇) (z₀ := z₉))
local notation "𝘟₂" => (trioSet (𝘟₁ 𝘏₁) (𝘟₁ 𝘏₂) (𝘟₁ 𝘏₃))

variable {C₈ : ℝ}
local notation "𝘟₆" => (r+pad m)
local notation "𝘟₇" => (alarm G 𝜋₅ d (𝘟₆+1) K₃ ν 𝘑₁ 𝘏₂ true)
local notation "𝘠₁" => (fun c₉ => flagged 𝘑₆ (Parcel.home (𝑎₅ B₉ c₉)) δ (fun _ => ()) () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₂ (𝑎₅ 𝘟₆ c₉) (fun g₇ j₇ => ¬(𝘝₆ g₇ ∧ 𝘝₇ j₇)))
local notation "𝘠₂" => (fun T₇ c₉ => c₉ ∉ 𝘏₄ T₇ ∧ CheckKind.detected G (𝑎₅ 𝘟₆ c₉) (𝑎₅ 𝘟₆ c₉) (𝘠₁ c₉) T₇ CheckKind.single)
local notation "𝘠₅" => (flaggedSet 𝘠₂)

variable {u₉ : Bool × Bool} {b₉ : C → X}
local notation "𝘠₆" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘠₇" => (𝘒₃ ∘ 𝘑₈)
local notation "𝘠₈" => (fun c₉ => NetPlan.select δ 𝘒₁ 𝘒₂ 𝘠₆ 𝘠₇ (b₉ c₉))
local notation "𝘠₉" => (fun c₉ u₇ => channel 𝘑₆ (Parcel.home (𝑎₅ B₉ c₉)) δ (fun _ => ()) () 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₂ (𝑎₅ 𝘟₆ c₉) G m σ C₈ (𝘠₈ c₉ u₇))
local notation "𝘡₂" => (Motion.allowance I m σ)
local notation "𝘡₆" => (menuPassed (𝑎₅ 𝘟₆) 𝘠₉ 𝘡₂)
local notation "𝘡₇" => (fun T₇ c₉ => c₉ ∉ 𝘏₄ T₇ ∧ c₉ ∉ 𝘟₇ T₇ ∧ ¬𝘡₆ T₇ c₉)
local notation "𝘡₈" => (flaggedSet 𝘡₇)

variable {ι₈ : Type} [Fintype ι₈] {x₈ : ι₈ ↪ X} {Z₈ : ℝ}
local notation "𝘢₀" => (trioSet 𝘟₇ 𝘠₅ 𝘡₈)

variable {q₉ : ℝ}
local notation "𝘣₈" => (fun r₇ => 𝘟₂ (Prod.fst r₇))
local notation "𝘣₉" => (fun r₇ => 𝘢₀ (Prod.fst r₇))
local notation "𝘤₀" => (trioSet 𝘚₂ 𝘣₈ 𝘣₉)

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
local notation "𝘦₄" => (F.bins ∘ 𝘑₇)
local notation "𝘦₅" => (F.bins ∘ 𝘑₈)

local notation "𝘧₀" => (fun z₇ => combineSets (𝘤₀ z₇) (𝘤₇ (Prod.fst z₇)))

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}
local notation "𝘩₁" => (stripTimes m' k' ℱ₉ ℛ₉)
local notation "𝘩₃" => (3*r₇+4096)
local notation "𝘩₆" => (bandOf m' k')

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₄" => (𝘩₃+(2*r₇+1))
local notation "𝘪₆" => (𝘩₆ 𝘥₉)
local notation "𝘪₇" => (fun b => (𝘪₆,p₉ b))

variable {J₇ J₈ : Type}
local notation "𝘫₁" => (dilate t U)
local notation "𝘫₂" => (Pricing.root 𝘫₁)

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
local notation "𝘼₃" => (σ^𝑑₄)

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
local notation "𝙈₂" => (2*(𝘪₄+1))
local notation "𝙈₄" => (𝙈₂+8)

local notation "𝙉₀" => (Beacon.length (m := m') G)
local notation "𝙉₁" => (Veil.route 𝙉₀ 𝘪₇)
local notation "𝙉₂" => (Beacon.readLevel (n := n') δ t U μ β 𝘫₂ 𝘫₁ i k' 𝙉₁)
local notation "𝙉₃" => (Finset.product 𝘩₁ (univ : Finset X))
local notation "𝙉₄" => (fun z : Beacon.Label m' X => 𝜋₅ (Prod.snd z))
local notation "𝙉₅" => (Veil.Lens.impact 𝘮₁ 𝙉₀ 𝙉₄ 𝙉₃ (𝙈₄+1) D₉ q₆ 𝙉₂)

variable {r₄ : κ₉ ≃ Ω₉} {T₄ : Record X (AH.side n')}

local notation "𝙈₃" => (Pricing.threshold q₅ 𝙈₂ k₈)
local notation "𝙈₈" => (Socket.Margin q₅ 𝘫₂ 𝘫₁ 𝙈₃ 𝙈₂ k₈)
local notation "𝙈₉" => (spacetime δ t U μ β i T)
local notation "𝙊₇" => (Matrix.det 𝙈₉ ≠ 0)

local notation "𝘱₅" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘱₆" => (𝘒₃ ∘ 𝘑₈)

variable {allow : X → X → Option Bool → Prop}

variable {H₀ : Header X n' m'} {U₀ : RawKey X n'} {G₀ : Finset X}
local notation "𝚂₆" => (collectHeader δ t U μ β i k' 𝙉₁ 𝘫₂ lot 𝙉₃ p₉ 𝘥₉ 𝘏₁ 𝘏₃)
local notation "𝚂₇" => (endpointJudge (m := m') G 𝘦₄ 𝘦₅ 𝘦₂ 𝘦₃ p₉ 𝘱₅ 𝘱₆ t β h' 𝜋₅ d w₈ 𝘚₀ (α₇ χ₇) m σ D₈ H₈ η)

variable {r₉ : ℕ}

local notation "𝚈₁" => (Set.range α₉,Set.range γ₉,T₄)
local notation "𝚈₆" => (traceBits I T₄)

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
variable {e₇ : Ω₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝙆₆" => (𝜋₅ ∘ α₉)

local notation "𝚊₃" => (SiteLens G 𝘦₄ 𝘱₅ 𝘦₂ (blankRecord T) 𝚈₆ 𝜋₅ 𝘮₁ 𝙆₆ 𝙆₁ 𝙆₀ 𝙆₄ L' 𝘍₂ h' t U β ν η 𝙆₅ m σ D₈ H₈)
local notation "𝚊₄" => (SiteLens G 𝘦₅ 𝘱₆ 𝘦₃ (blankRecord T) 𝚈₆ 𝜋₅ 𝘮₁ 𝙆₆ 𝙆₁ 𝙆₀ 𝙆₄ L' 𝘍₂ h' t U β ν η 𝙆₅ m σ D₈ H₈)
local notation "𝚊₆" => (fun j => 𝚊₃ (α₉ j) (e₈ j))
local notation "𝚊₇" => (fun j => 𝚊₄ (γ₉ j) (e₇ j))

local notation "𝚌₀" => (fun b => ¬Photo.adjacent δ (p₉ (!b)) (p₉ b))

variable {G₁ : Finset X}
local notation "𝚎₀" => (selectRaw 𝘦₄ 𝘦₅ δ p₉ (Prod.fst H₀) (𝚂₇ H₀) G₁ none T = 𝚈₁)
local notation "𝚎₁" => (Prod.fst H₀ = blankRecord T)
local notation "𝚎₂" => ((sieveKey 𝘦₄ 𝘦₅ δ p₉ 𝚂₆ 𝚂₇ (fun T₇ x₇ => ∃ c₇, x₇ ∈ 𝑎₅ 1 c₇ ∧ c₇ ∉ 𝘧₀ (T₇,χ₇) ∧ c₇ ∉ 𝙉₅ (T₇,lot))) none T = (H₀,G₁,Set.range α₉,Set.range γ₉,T₄))

local notation "𝚎₃" => (terminalCenters α₉ γ₉ p₉)
local notation "𝚎₄" => (G₀ = 𝚎₃)
local notation "𝚎₅" => (keyZone 𝜋₅ d r₉ G₁)
local notation "𝚎₆" => (ChartCover δ 𝒮₉ 𝒟₉ (blankRecord T) L' 𝘏₂ 𝑓₉ 𝑔₉ 𝘏₁ 𝘏₃ t U μ β 𝚈₁ 𝘑₇ 𝘑₈ 𝘦₂ 𝘦₃ 𝚎₅)
local notation "𝘳₇" => (A.vertex G o (4*w))

local notation "𝚓₆" => (b₉ = 𝘳₇)

variable {c₁₀ c₁₁ : C}

variable {P₈ : Socket κ₉ Ω₉ (Strip X I (AH.side n'))}
variable {f₃ f₅ : κ₉ → ((Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))))}
variable {r₃ : κ₉ ≃ Ω₉}

variable {T₃ : Record X (AH.side n')}

variable {r₅ : ℕ}
local notation "𝚖₀" => (Real.exp (ν*((∑ b, 𝘱₅ b)+(∑ b, 𝘱₆ b))))
local notation "𝚖₁" => (𝚖₀*(8:ℝ)^𝑑₄)
local notation "𝚖₂" => (𝚖₀*(tubeMass I D₈)^2/4)
local notation "𝚖₃" => (fun T₇ => 𝘧₀ (T₇,χ₇))
local notation "𝚖₄" => (fun T₇ => 𝙉₅ (T₇,lot))
local notation "𝚖₆" => (fun s => Scene.Funded s δ t U μ β i p₉ 𝘥₉ T src₉ dst₉ 𝘮₀ 𝘮₁ k₈ N₇ N₈ 𝙈₂ 𝘫₂ 𝘫₁ 𝙈₃ 𝘼₃ 𝚖₁ 𝚖₂ u₇ H 𝚖₃ 𝚖₄)

local notation "𝚗₀" => (Recording (j₁ := j₁) (j₂ := j₂) (q' := q') (F := F) (δ := δ) (t := t) (U := U) (μ := μ) (β := β) (ν := ν) (η := η) (A' := A') (W' := W') (K := K) (L' := L') (h' := h') (m' := m') (k' := k') (w := w) (r := r) (m := m) (σ := σ) (D₈ := D₈) (K₃ := K₃) (v := v) (u₈ := u₈) (p₈ := p₈) (C₈ := C₈) (H₈ := H₈) (b₄ := b₄) (w₈ := w₈) (r₈ := r₈) (r₅ := r₅) (r₉ := r₉) (r₇ := r₇) (l := l) (k₉ := k₉) (ε₉ := ε₉) (Z₈ := Z₈) (d := d) (src₉ := src₉) (dst₉ := dst₉) (d₇ := d₇) (N₈ := N₈) (k₈ := k₈) (H := H) (N₇ := N₇) (u₇ := u₇) (q₅ := q₅) (n' := n') (q₆ := q₆) (D₉ := D₉))
local notation "𝛂₁" => (fun s => Readout s G o 𝜋₅ t U μ β i src₉ dst₉ D₈ σ 𝘪₇ (Trio.periods A' q'*3) (2*Rules.moves I m σ) (Trio.schedule A') k' 𝘩₁ T)

local notation "𝚗₂" => (fun s => Scene.Classifies s (sieveKey 𝘦₄ 𝘦₅ δ p₉ 𝚂₆ 𝚂₇ (fun T₇ x₇ => ∃ c₇, x₇ ∈ 𝑎₅ 1 c₇ ∧ c₇ ∉ 𝘧₀ (T₇,χ₇) ∧ c₇ ∉ 𝙉₅ (T₇,lot))) ((sieveKey 𝘦₄ 𝘦₅ δ p₉ 𝚂₆ 𝚂₇ (fun T₇ x₇ => ∃ c₇, x₇ ∈ 𝑎₅ 1 c₇ ∧ c₇ ∉ 𝘧₀ (T₇,χ₇) ∧ c₇ ∉ 𝙉₅ (T₇,lot))) none T))

include h₉ in
set_option maxHeartbeats 9600000 in
theorem key_mount (h : 𝚗₀) (hp : (∀ c b, p₉ b ∈ P₇ c)) (hb : 𝚓₆) (hk : 𝚎₂) (hn : 𝙊₇)
    (hx : Injective α₉) (hy : Injective γ₉) (hp' : (∀ b, (fun b => (fun T₇ x₇ => ∃ c₇, x₇ ∈ 𝑎₅ 1 c₇ ∧ c₇ ∉ 𝘧₀ (T₇,χ₇) ∧ c₇ ∉ 𝙉₅ (T₇,lot)) T (p₉ b)) b)) (hs : (∀ b, 𝚌₀ b))
    (he₀ : 𝚎₄) (hu : (∀ i, 𝚊₆ i)) (hv : (∀ j, 𝚊₇ j)) : (𝙈₈ ∧ (∃ s, 𝚗₂ s ∧ 𝚖₆ s ∧ 𝛂₁ s)) := by
  obtain ⟨c',_,ht₀,_⟩ := hp' false
  have ht := (A.usable o G 𝕍 ha ht₀).2.2.2.1
  have hz : 𝚎₆ := A.key_cover o G 𝕍 ha h₉ h.focus h.timing hk h.original h.inside
    h.scanning h.room
  obtain ⟨hz',h₁,h₂,h₃⟩ := A.limit_cover o G 𝕍 ha hk hp' hz he₀
  have hl := A.key_plan o G 𝕍 ha h₉ hz' h₁ h₂ (zero_le_one.trans h.positive) h.ceiling
    h.wide h.reach h.covered hu hv
  have he : 𝚎₁ := congrArg Prod.fst (sieveKey.read hk).1.symm
  have hr : 𝚎₀ := (sieveKey.read hk).2.2
  have hw : 1 ≤ w₈ := (Nat.le_add_right _ _).trans h.width
  have hv' := A.key_port o G 𝕍 ha h₉ h.focus h.timing (hp' false) hp h.reach h.narrow
    h.small h.original h.inside hw hk h.positiveRadius
  refine A.key_fund o G 𝕍 ha h₉ h hp hb hk hn hx hy h₁ h₂ hu hv ht ?_ ?_ ?_
  · exact fun _ hmem => A.key_range o G 𝕍 ha h₉ he hr hv' h.permit he₀ h.centers hmem
  · exact A.key_tests o G 𝕍 ha h₉ h.timing he hr hz' hl hx hy h₁ h₂ h₃ hs
  exact A.key_yard o G 𝕍 ha h₉ h.focus h.timing ht hz' h.padded h.positiveRadius h₁ h₃
    h.centers.ge h.small h.height h.volume

end Atlas

end AH.Mosaic
