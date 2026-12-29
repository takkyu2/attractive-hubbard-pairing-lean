module

public import Pairing.SeasonCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Residual supply in every passing cell of a reconstructed array -/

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
local notation "a₀" => (w:ℝ)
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

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)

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
local notation "𝘚₄" => (Thinning.selected 𝜋₅ 𝘚₀ (𝘙₅ T) (α₇ χ₇))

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
local notation "𝘦₆" => (𝘥₅ 𝘏₁)
local notation "𝘦₇" => (𝘥₅ 𝘏₃)

local notation "𝘧₀" => (fun z₇ => combineSets (𝘤₀ z₇) (𝘤₇ (Prod.fst z₇)))

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

local notation "𝘨₉" => (fun c₇ => c₇ ∉ 𝘧₀ (T,χ₇))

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
local notation "𝘯₅" => (mute δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ E₉)

variable {H₈ : ℝ} {r₈ : ℕ}

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝘷₁" => (Table.Cells.mk (𝜋₅ ∘ α₉) (𝜋₅ ∘ γ₉) 𝘮₀ d 1 w₈)
local notation "𝘷₆" => (fun j => 𝜋₅ (γ₉ (r₉ j)) = c₉ j)
local notation "𝘷₇" => (fun j => α₉ j ∈ 𝑎₅ 1 (c₉ j))

variable [Fintype C] (h₉ : ((Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')))
local notation "𝘸₀" => (A.booths (T := T) (α₉ := α₉) (γ₉ := γ₉) (p₉ := p₉) (E₉ := E₉) (C₇ := C₇) (w₈ := w₈) (r₈ := r₈) o G 𝕍 ha h₉ e₈ r₉)
local notation "𝘸₃" => (Rules.table 𝘸₀ m σ D₈ H₈ η)

local notation "𝘹₆" => (fun j => (𝘷₇ j ∧ 𝘷₆ j))

variable {ε₉ : ℝ} {k₉ : ℕ}

open AH.Label
variable {E₉' : Type} [Fintype E₉'] {src₉ dst₉ : E₉' → C}
    {k₈ N₇ N₈ d₇ : ℕ} {u₇ : ℝ}
local notation "𝘼₀" => (Table.frame 𝘸₃ 𝘷₁)
local notation "𝘼₁" => (Table.grant 𝘸₃ D₈)
local notation "𝘼₃" => (σ^𝑑₄)
local notation "𝘼₄" => (Frame.good 𝘼₀ 𝘼₃ 𝘼₁)

variable {f₈ : Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))}

local notation "𝘾₂" => (Table.Recorder 𝘸₃ T 𝘦₂ 𝘦₃ t β)

variable {j₇ : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c))))}

open Pulse
variable {i₉ : κ₉} {f₉ : κ₉ → ((Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))))}
local notation "𝙃₆" => (terminals I α₉ γ₉ p₉ 𝘦₆ 𝘥₉ 𝘦₇)

variable {ϕ₉ : Z → Trio.Slot p₀} {u₉ : Word Z I}

variable {J₅ : ℕ} [NeZero J₅] {lot : Beacon.Bond m' X → Fin J₅}
    {q₅ q₆ : ℝ} {D₉ : ℕ} {ans : Beacon.Bond m' X → Prop}
local notation "𝙈₂" => (2*(𝘪₄+1))
local notation "𝙈₃" => (Pricing.threshold q₅ 𝙈₂ k₈)
local notation "𝙈₄" => (𝙈₂+8)

local notation "𝙉₀" => (Beacon.length (m := m') G)
local notation "𝙉₁" => (Veil.route 𝙉₀ 𝘪₇)
local notation "𝙉₂" => (Beacon.readLevel (n := n') δ t U μ β 𝘫₂ 𝘫₁ i k' 𝙉₁)
local notation "𝙉₃" => (Finset.product 𝘩₁ (univ : Finset X))
local notation "𝙉₄" => (fun z : Beacon.Label m' X => 𝜋₅ (Prod.snd z))
local notation "𝙉₅" => (Veil.Lens.impact 𝘮₁ 𝙉₀ 𝙉₄ 𝙉₃ (𝙈₄+1) D₉ q₆ 𝙉₂)
local notation "𝙉₆" => (𝙉₅ (T,lot))
local notation "𝙉₈" => (fun z => 𝙉₂ T z ≤ Veil.Gate.tick (lot z))

local notation "𝙊₀" => (fun (g₈ : 𝘾₂) => Table.Recorder.inspection g₈ 𝙃₆ 𝘯₅ U μ i k' 𝙉₁ 𝘫₂ lot 𝙉₃ 𝜋₅ 𝘮₁ 𝘷₁ ans)
local notation "𝙊₁" => (fun (g₈ : 𝘾₂) => Table.Recorder.scene g₈ 𝘦₆ 𝘥₉ 𝘦₇ 𝘯₅ 𝘷₁ (𝙊₀ g₈) r₉ f₉)
local notation "𝙊₂" => (fun (g₈ : 𝘾₂) => Scene.Screened (𝙊₁ g₈) δ t U μ β i p₉ 𝘥₉ T 𝘮₁ 𝙈₂ 𝘫₂ 𝘫₁ 𝙈₃ 𝙉₆)
local notation "𝙊₄" => (fun z y => 𝙉₈ (z,y) ↔ ans (z,y))

local notation "𝙋₀" => (passZone 𝙉₃ 𝘮₁ 𝙉₄ (𝘪₄+2) ans)
local notation "𝙋₂" => (fun c₇ => c₇ ∉ 𝙉₆)
local notation "𝙋₃" => (fun c₇ => 𝘨₉ c₇ ∧ 𝙋₀ c₇)
local notation "𝙋₆" => (fun c₇ => Min.min (𝘙₄ T c₇) 𝘚₄)
local notation "𝙋₇" => (fun c₇ => univ.filter fun j => c₉ j = c₇)
local notation "𝙋₈" => (fun c₇ => LE.le (𝙋₆ c₇) (Finset.image α₉ (𝙋₇ c₇)))
local notation "𝙋₉" => (fun c₇ => H ≤ ((Finset.card (𝙋₇ c₇)):ℝ))

local notation "𝙌₆" => (fun c₇ => 𝘨₉ c₇ ∧ 𝙋₂ c₇)
local notation "𝙌₇" => (Frame.reserve 𝘼₀ 𝘼₃ 𝘼₁ r₉)

local notation "𝙍₀" => (fun (g₈ : 𝘾₂) => Frame.Tests.leftover (𝙊₀ g₈) 𝘼₃ 𝘼₁ r₉ f₉)
local notation "𝙍₁" => (fun (g₈ : 𝘾₂) c₇ => H ≤ 𝙍₀ g₈ c₇)
local notation "𝙍₂" => (fun c₇ => 𝙋₃ c₇ → 𝙋₈ c₇)
local notation "𝙍₃" => (fun c₇ => 𝙌₆ c₇ → 𝙋₉ c₇)

omit [NeZero (cell K₃ ν)] [NeZero J₅] in
set_option maxHeartbeats 3600000 in
theorem remaining (g₈ : 𝘾₂) (h : 𝙊₂ g₈) (hg : ∀ j, 𝘼₄ j)
    (hx : ∀ j, 𝘹₆ j) (hh : 𝙋₉ c) (he : 𝙋₂ c) : 𝙍₁ g₈ c := by
  have hs : 𝙍₀ g₈ c = 𝙌₇ c := h.stock 𝘼₃ 𝘼₁ c he
  have ha' : 𝙌₇ c = ((𝙋₇ c).card : ℝ) :=
    Frame.reserve_count (r := r₉) (site := c₉) 𝘼₀ hg
      (fun j => (in_area (π := 𝜋₅)).mp (hx j).1) (fun j => (hx j).2) c
  exact le_trans hh (hs.trans ha').symm.le

set_option maxHeartbeats 2800000 in
theorem count_if (ha₀ : ∀ z ∈ 𝙉₃, ∀ y, 𝙊₄ z y) (hc : ∀ c₇, 𝙍₂ c₇) :
    ∀ c₇, 𝙍₃ c₇ := by
  intro c₇ hn
  exact A.counted o G 𝕍 ha hn.1 (hc _ ⟨hn.1,A.answers_near o G 𝕍 ha₀ hn.2⟩)

end Atlas

end AH.Mosaic
