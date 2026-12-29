module

public import Pairing.SeasonBooths
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical stock for every permitted ordinary or punctured destination -/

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
local notation "𝘎₉" => Parcel.blot δ (𝑎₅ B₉) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved 𝘎₄ 𝘎₀
local notation "𝘏₀" => (fun s₇ T₇ x₇ => obstruction 𝘎₉ T₇ x₇ ∨ escape I (𝑎₅ r) (𝑎₅ (r+pad m)) (𝑎₅ B₉) F j₁ j₂ s₇ L' T₇ x₇)
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row
local notation "𝘏₄" => tripleSet (𝘏₀ 𝘏₁) (𝘏₀ 𝘏₂) (𝘏₀ 𝘏₃)

local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')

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
local notation "𝘕₁" => (occupancyCap I K₃ ν)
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
local notation "𝘟₅" => (Outlook I m σ D₈ K₃ v r u₈ p₈ C₈)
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

local notation "𝘦₀" => (F.portion (And.left (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₁" => (F.portion (And.right (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₂" => (Bin.indices (Trio.full 𝘦₀))
local notation "𝘦₃" => (Bin.indices (Trio.full 𝘦₁))
local notation "𝘦₄" => (F.bins ∘ 𝘑₇)
local notation "𝘦₅" => (F.bins ∘ 𝘑₈)

local notation "𝘧₀" => (fun z₇ => combineSets (𝘤₀ z₇) (𝘤₇ (Prod.fst z₇)))

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

local notation "𝘨₇" => (fun j => α₉ j ∈ 𝘙₄ T (c₉ j) ∧ γ₉ (r₉ j) = 𝘙₂ T (α₉ j))
local notation "𝘨₉" => (fun c₇ => c₇ ∉ 𝘧₀ (T,χ₇))

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₂" => (staticPool δ 𝒮₉ 𝒟₉ T L' 𝘏₂ (joinedBand 𝘦₂ 𝘦₃) E₉)

variable {J₇ J₈ : Type}

variable (g₉ : ((Convoy δ (F.full.indices) (F.bins) T L' (𝕍.middle.row) (𝕍.start.row) (𝕍.finish.row) ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Bin.indices (Trio.full ((F.portion (And.left (Trio.Views.lengths ha 𝕍))))))) ((Bin.indices (Trio.full ((F.portion (And.right (Trio.Views.lengths ha 𝕍))))))) t U μ β α₉ γ₉ p₉ r₉)))

local notation "𝘮₀" => (𝜋₅ ∘ p₉)

variable {C₇ : Finset C} {V₇ : X → Prop}
local notation "𝘯₄" => (fun y₇ => ∃ c₇ ∈ C₇, deepSite δ (𝑎₅ r c₇) y₇)
local notation "𝘯₅" => (mute δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ E₉)
local notation "𝘯₆" => (Road δ T 𝘦₄ 𝘯₅ 𝘪₂ 𝘯₄)
local notation "𝘯₇" => (Road δ T 𝘦₅ 𝘯₅ 𝘪₂ 𝘯₄)

variable {H₈ : ℝ} {r₈ : ℕ}
local notation "𝘱₀" => (reachSize σ D₈ H₈)
local notation "𝘱₃" => (𝘱₀ ≤ ((r₈*(4*w):ℕ):ℝ))
local notation "𝘱₄" => (r₈+3 ≤ r)
local notation "𝘱₅" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘱₆" => (𝘒₃ ∘ 𝘑₈)

local notation "𝘳₀" => (m:ℝ)
local notation "𝘳₂" => (bulk 1 (r+1))
local notation "𝘳₃" => (64*physicalFactor K₃/v)
local notation "𝘳₄" => (2*𝘳₂*𝘳₃+2 ≤ 𝘳₀)
local notation "𝘳₅" => (𝘳₂*𝘳₀^2*𝘕₁)
local notation "𝘳₇" => (A.vertex G o (4*w))

local notation "𝘶₀" => (((2*1+4)*(4*w):ℕ):ℝ)
local notation "𝘶₅" => (Z₈+1 ≤ C₈*σ)

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝘷₁" => (Table.Cells.mk (𝜋₅ ∘ α₉) (𝜋₅ ∘ γ₉) 𝘮₀ d 1 w₈)
local notation "𝘷₅" => (r₉.symm a₉.y)
local notation "𝘷₆" => (fun j => 𝜋₅ (γ₉ (r₉ j)) = c₉ j)
local notation "𝘷₇" => (fun j => α₉ j ∈ 𝑎₅ 1 (c₉ j))
local notation "𝘷₈" => (fun j x₉ => x₉ ∈ 𝑎₅ 2 (c₉ j))
local notation "𝘷₉" => (Table.Cells.permit 𝘷₁ j₉ a₉)

variable [Fintype C] (h₉ : ((Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')))
local notation "𝘸₀" => (A.booths (T := T) (α₉ := α₉) (γ₉ := γ₉) (p₉ := p₉) (E₉ := E₉) (C₇ := C₇) (w₈ := w₈) (r₈ := r₈) o G 𝕍 ha h₉ e₈ r₉)
local notation "𝘸₄" => (Rules.Stock 𝘸₀ m 𝘍₂ σ D₈ H₈ η Z₈ 𝘶₀ (𝘳₀^4))
local notation "𝘸₉" => (fun j => 𝘨₉ (c₉ j))

local notation "𝘹₀" => (fun c₆ e₆ => Nonempty (Retain e₆ (Parcel.home (𝑎₅ B₉ c₆)) (fun j => e₆ j ∈ 𝑎₅ B₉ c₆) (fun _ => ()) True ()) ∧ Prepared e₆ δ (fun j => e₆ j ∈ 𝑎₅ B₉ c₆) True 𝘦₂ 𝘦₄ T K L' h' t U β η ∧ Prepared e₆ δ (fun j => e₆ j ∈ 𝑎₅ B₉ c₆) True 𝘦₃ 𝘦₅ T K L' h' t U β η)
local notation "𝘹₁" => (fun j => 𝘹₀ (c₉ j) (e₈ j))
local notation "𝘹₂" => (fun j => c₉ j ∈ C₇)
local notation "𝘹₃" => (fun j => c₉ j ∉ 𝘏₄ T)
local notation "𝘹₄" => (fun j => g₉.atMid j ∈ E₉)
local notation "𝘹₆" => (fun j => (𝘷₇ j ∧ 𝘷₆ j))

local notation "𝘺₁" => (fun j a => p₉ a ∈ P₇ (c₉ j))
local notation "𝘺₂" => (fun j => Entry G 𝘦₄ 𝘱₅ 𝘯₆ (scanDial (e₈ j) 𝘦₂ T t β h') m 𝘍₂ σ D₈ H₈ η Z₈ 𝘶₀ 𝘳₅ (α₉ j) p₉ (𝘷₈ j))
local notation "𝘺₃" => (fun j => Exit G 𝘦₅ 𝘱₆ 𝘯₇ (scanDial (e₈ j) 𝘦₃ T t β h') m 𝘍₂ σ D₈ H₈ η Z₈ 𝘶₀ 𝘳₅ (γ₉ (r₉ j)) p₉ (𝘷₈ j))
local notation "𝘺₄" => (fun j => 𝘺₂ j ∧ 𝘺₃ j)
local notation "𝘺₅" => (Table.Cells.permit 𝘷₁)

omit [Fintype κ₉] [Fintype Ω₉] [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 2300000 in
theorem assemble_booth (hn : 𝘳₄) (hx : ∀ j, 𝘹₆ j) (ho : ∀ j, 𝘺₄ j)
    (ha' : 𝘷₉) : 𝘸₄ j₉ a₉ := by
  have h₁ := (ho j₉).1
  have h₂ := (ho 𝘷₅).2
  dsimp only at h₂
  rw [Equiv.apply_symm_apply] at h₂
  exact h₉.season.join_stock (P := 𝘷₈ j₉) (Q := 𝘷₈ 𝘷₅) hn 𝘸₀ h₁ h₂
    (A.open_cells o G (fun j => (hx j).2) (hx j₉).1 ha')

set_option maxHeartbeats 4400000 in
theorem real_stock (hf : 𝘐₇) (hc : 𝘍₇) (hv : 𝘟₅) (ht : ∀ j, 𝘸₉ j)
    (hx : ∀ j, 𝘨₇ j) (he : ∀ j, 𝘹₂ j) (hm : ∀ j, 𝘹₄ j) (hw : ∀ j, 𝘹₁ j)
    (hh : 𝘱₃) (hr : 𝘱₄) (hη : 12*η ≤ 1) (hz : 𝘶₅) (hn : 𝘳₄)
    (hb : b₉ = 𝘳₇) (hp : ∀ j a, 𝘺₁ j a) :
    ∀ j a, 𝘺₅ j a → 𝘸₄ j a := by
  have hg (j) : 𝘹₃ j := (A.usable o G 𝕍 ha (ht j)).2.2.2.1
  have hi (j) : 𝘹₆ j := (A.booth_cells o G 𝕍 ha h₉ hf hc (hg j) (hx j)).1
  have ho (j) : 𝘺₄ j := A.booth_offers o G 𝕍 ha g₉ h₉ hf hc hv (ht j) (hx j)
    (he j) (hm j) (hw j) hh hr hη hz hb (hp j)
  exact fun _ _ hh' => A.assemble_booth o G 𝕍 ha h₉ hn hi ho hh'

end Atlas

end AH.Mosaic
