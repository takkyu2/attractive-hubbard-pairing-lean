module

public import Pairing.SeasonEdition
public import Pairing.EditionGauged
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Use the same recovered classes for winding and supply -/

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
local notation "𝘌₂" => (Trio.periods A' q')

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
local notation "𝘪₉" => (𝘌₂*3)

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

local notation "𝘱₅" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘱₆" => (𝘒₃ ∘ 𝘑₈)

variable {allow : X → X → Option Bool → Prop}

variable {H₀ : Header X n' m'} {U₀ : RawKey X n'} {G₀ : Finset X}

variable {r₉ : ℕ}

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
variable {e₇ : Ω₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

local notation "𝚌₀" => (fun b => ¬Photo.adjacent δ (p₉ (!b)) (p₉ b))

variable {G₁ : Finset X}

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

local notation "𝚗₀" => (Recording (j₁ := j₁) (j₂ := j₂) (q' := q') (F := F) (δ := δ) (t := t) (U := U) (μ := μ) (β := β) (ν := ν) (η := η) (A' := A') (W' := W') (K := K) (L' := L') (h' := h') (m' := m') (k' := k') (w := w) (r := r) (m := m) (σ := σ) (D₈ := D₈) (K₃ := K₃) (v := v) (u₈ := u₈) (p₈ := p₈) (C₈ := C₈) (H₈ := H₈) (b₄ := b₄) (w₈ := w₈) (r₈ := r₈) (r₅ := r₅) (r₉ := r₉) (r₇ := r₇) (l := l) (k₉ := k₉) (ε₉ := ε₉) (Z₈ := Z₈) (d := d) (src₉ := src₉) (dst₉ := dst₉) (d₇ := d₇) (N₈ := N₈) (k₈ := k₈) (H := H) (N₇ := N₇) (u₇ := u₇) (q₅ := q₅) (n' := n') (q₆ := q₆) (D₉ := D₉))

variable [Fintype Λ₇] {lot₇ : Λ₇ → Beacon.Bond m' X → Fin J₅}
variable {ρ₈ : C → C → ℕ}
local notation "𝚘₀" => (fun χ => collectHeader δ t U μ β i k' 𝙉₁ 𝘫₂ (lot₇ χ) 𝙉₃ p₉ 𝘥₉ 𝘏₁ 𝘏₃)
local notation "𝚘₁" => (fun χ => endpointJudge (m := m') G 𝘦₄ 𝘦₅ 𝘦₂ 𝘦₃ p₉ 𝘱₅ 𝘱₆ t β h' 𝜋₅ d w₈ 𝘚₀ (α₇ χ) m σ D₈ H₈ η)
local notation "𝚘₅" => (tighten (tighten ξ))
local notation "𝚘₆" => (tighten (𝚘₅/2))
local notation "𝚘₇" => (Fibre.Deck.Layout.tolerance 3 k₈ N₇ 𝚘₅)
local notation "𝚘₈" => (Fibre.Deck.Layout.budget (Veil.rate 3 N₇) (tighten ξ))
local notation "𝚘₉" => (Beacon.samples δ t U μ β i (AH.side n'))
local notation "𝚙₀" => (Cubic.Mass.law 𝚘₉ (Beacon.ScaledMass.positive (Trio.Sampled.mass (Run.samples h₉ o))))
local notation "𝚙₁" => (Rare (Edition.mixLaw ξ₇ 𝚙₀) ρ₈ 𝘧₀ 𝚘₆)
local notation "𝚙₂" => (Rare (Veil.Gate.choose 𝚙₀ J₅ (Beacon.Bond m' X)) ρ₈ 𝙉₅ 𝚘₆)
local notation "𝚙₄" => (fun D => Edition.Secured D src₉ dst₉ p₉ 𝘥₉ 𝘮₀ 𝘮₁ ρ₈ k₈ N₇ N₈ 𝘼₃ 𝚖₁ 𝚖₂ H ξ)
local notation "𝚙₆" => (k₈ ≤ 𝙈₂)
local notation "𝚙₇" => (𝚘₅/2 ≤ 1/8)

variable {base : C → ℤ} {jump : E₉' → ℤ} {θ : ℝ} {A₇ : ℕ}
local notation "𝛀₀" => (fun x : X => ((ZMod.val (Cell.coord G o x i)):ℤ))
local notation "𝛀₁" => (Assigned.Chart src₉ dst₉ 𝜋₅ (AH.side l) 𝛀₀ base jump)
local notation "𝛀₂" => (16*(D₈*σ) ≤ (AH.side l:ℝ))
local notation "𝛀₃" => (𝙉₀ (𝘪₇ true) (𝘪₇ false) ≤ 2)
local notation "𝛀₄" => (Beacon.Control l 𝘪₉ 𝙆₀ A₇ t U 𝘌₀ θ)
local notation "𝛀₅" => (Finset.card 𝘩₁ ≤ A₇)
local notation "𝛀₆" => (Beacon.clockBad (n := n') (X := X) l k' 𝘩₁)
local notation "𝛀₉" => (𝘮₀ true = 𝘮₀ false)

local notation "𝛄₀" => (𝚙₀ (fun T₇ => bit (𝛀₆ T₇)) ≤ 1/4)

set_option maxHeartbeats 8400000 in
theorem key_gauged (h : 𝚗₀) (hp : (∀ c b, p₉ b ∈ P₇ c)) (hb : 𝚓₆) (hs : (∀ b, 𝚌₀ b))
    (hU : u₇ = 𝚘₇) (hQ : q₅ = 𝚘₈) (hk : 𝚙₆) (hx : 𝚙₇)
    (hM : (∀ T₇ : Record X (AH.side n'), 0 ≤ Records.mass U β T₇)) (ht : fairTable ξ₇ lot₇) (hl : 𝚙₁) (hr : 𝚙₂)
    (ha₇ : 𝛀₁) (hl₇ : 𝛀₂) (hp₇ : 𝛀₃) (hs₇ : 𝛀₄) (hd₇ : 𝛀₅) (hc₇ : 𝛀₉) (hb₇ : 𝛄₀) : (∃ (J Ω : Type) (_ : Fintype J) (_ : Fintype Ω) (D : Edition C J Ω δ n' t U μ β i), 𝚙₄ D ∧ ∃ S : Album.Lifts (Stencil.album (Edition.stencil D)) src₉ dst₉ (AH.side l) jump, Album.Lifts.error S (Edition.turns D (AH.side l)) (2*(θ/(AH.side l:ℝ)))) := by
  subst u₇ q₅
  have hσ : 0 < σ := by linarith only [h₉.season.large]
  have hm : 0 < 𝘼₃ := pow_pos hσ _
  have hq : 0 ≤ 𝚘₅ := sq_nonneg _
  have he := Edition.gauge_collect (P := (fun χ T₇ => ¬𝛀₆ T₇ ∧ (fun χ T₇ => Matrix.det (spacetime δ t U μ β i T₇) ≠ 0 ∧ ∀ b, (fun χ T₇ x₇ => ∃ c₇, x₇ ∈ 𝑎₅ 1 c₇ ∧ c₇ ∉ 𝘧₀ (T₇,χ) ∧ c₇ ∉ 𝙉₅ (T₇,lot₇ χ)) χ T₇ (p₉ b)) χ T₇)) (key := (fun χ => sieveKey 𝘦₄ 𝘦₅ δ p₉ (𝚘₀ χ) (𝚘₁ χ) ((fun χ T₇ x₇ => ∃ c₇, x₇ ∈ 𝑎₅ 1 c₇ ∧ c₇ ∉ 𝘧₀ (T₇,χ) ∧ c₇ ∉ 𝙉₅ (T₇,lot₇ χ)) χ)))
    (L := AH.side l) (base := base) (jump := jump) (θ := θ) (bad := 𝛀₆)
    (p := p₉) (p₁ := 𝘮₀) (τ := 𝘥₉) (u := src₉) (v := dst₉) (N' := N₈)
    (y := 𝚖₁) (c := 𝚖₂) (H := H) hM (h₉.samples o).mass.positive hm (A.measure.route 𝘮₀)
    (h₉.growth.shortcut 𝘮₀) hk h.prices.margin hq hx ht hl hr hc₇ hb₇
  have hi (x T) (hg : ¬𝛀₆ T) (hd : Matrix.det (spacetime δ t U μ β i T) ≠ 0)
      (h₁ : ∀ b, 𝘮₀ b ∉ 𝘧₀ (T,x)) (h₂ : ∀ b, 𝘮₀ b ∉ 𝙉₅ (T,lot₇ x)) :
      (fun χ T₇ => ¬𝛀₆ T₇ ∧ (fun χ T₇ => Matrix.det (spacetime δ t U μ β i T₇) ≠ 0 ∧ ∀ b, (fun χ T₇ x₇ => ∃ c₇, x₇ ∈ 𝑎₅ 1 c₇ ∧ c₇ ∉ 𝘧₀ (T₇,χ) ∧ c₇ ∉ 𝙉₅ (T₇,lot₇ χ)) χ T₇ (p₉ b)) χ T₇) x T := by
    refine ⟨hg,hd,fun b => ⟨𝘮₀ b,?_,h₁ b,h₂ b⟩⟩
    exact in_area.mpr ((A.measure.self _).trans_le (by decide))
  obtain ⟨D,hD⟩ := he hi fun x T hd => ((A.key_classify (χ₇ := x) (T := T)
    (lot := lot₇ x) (α₇ := α₇) o G 𝕍 ha h₉ h hp hb hd.2.1 hd.2.2 hs).2).imp fun _ hh =>
      ⟨hh.1,hh.2.1,hh.2.2 base jump θ A₇ ha₇ hl₇ hp₇ hs₇ hd₇ hd.1⟩
  exact ⟨_,Λ₇,_,_,D,hD⟩

end Atlas

end AH.Mosaic
