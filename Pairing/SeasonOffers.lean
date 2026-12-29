module

public import Pairing.SeasonSide
public import Pairing.SeasonAway
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Endpoint offers for any passenger muted at the central observation -/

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
local notation "𝑮₅" => (Mesh (AH.side l) n (4*w))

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

local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₇" => (Parcel.home 𝘏₆)
local notation "𝘏₈" => (fun _ : ↥𝘏₆ => ())
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

local notation "𝘑₁" => (F.bins (𝕍.middle.post,some false))

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)
local notation "𝘒₁" => (fun j => Bin.first (F.bins (𝘑₇ j)))
local notation "𝘒₂" => (fun j => Bin.first (F.bins (𝘑₈ j)))
local notation "𝘒₃" => (Heat.ticks 𝒟₉ τ₆)

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning
local notation "𝘕₁" => (occupancyCap I K₃ ν)

open Census.Face

variable [NeZero (cell K₃ ν)]

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}

local notation "𝘛₃" => (Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')

variable {kind : CheckKind} {E₇ : ℝ} {P₇ : C → Finset X}

variable {D₈ : ℝ} {u₈ : ℕ}

local notation "𝘝₆" => (stableTrip m σ 𝘒₁ (𝘒₃ ∘ 𝘑₇) (I := I))
local notation "𝘝₇" => (stableTrip m σ 𝘒₂ (𝘒₃ ∘ 𝘑₈) (I := I))

variable {p₈ : ℝ}

local notation "𝘟₁" => (fun z₉ => A.issues o G 𝕍 ha (r := r) (m := m) (w := w) (i := i) (t := t) (U := U) (μ := μ) (β := β) (η := η) (L' := L') (h' := h') (σ := σ) (P₇ := P₇) (z₀ := z₉))
local notation "𝘟₂" => (trioSet (𝘟₁ 𝘏₁) (𝘟₁ 𝘏₂) (𝘟₁ 𝘏₃))
local notation "𝘟₃" => (c ∉ 𝘟₂ T)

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
local notation "𝘢₁" => (c ∉ 𝘢₀ T)

variable {q₉ : ℝ}

open Heat.Motion.Passage
variable {τ₇ : Stamp (AH.side n') (Sweep.width X I)}

local notation "𝘦₀" => (F.portion (And.left (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₁" => (F.portion (And.right (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₂" => (Bin.indices (Trio.full 𝘦₀))
local notation "𝘦₃" => (Bin.indices (Trio.full 𝘦₁))
local notation "𝘦₄" => (F.bins ∘ 𝘑₇)
local notation "𝘦₅" => (F.bins ∘ 𝘑₈)

local notation "𝘧₅" => (seated I 𝘏₆ 𝒮₉ 𝒟₉ T L' 𝑓₉ 𝑔₉ 𝘏₂ 𝘏₉)

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₂" => (staticPool δ 𝒮₉ 𝒟₉ T L' 𝘏₂ (joinedBand 𝘦₂ 𝘦₃) E₉)

variable {J₇ J₈ : Type}
variable {M₇ : ((Table δ ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))))) κ₉ Ω₉ J₇ J₈))}

variable (g₉ : ((Convoy δ (F.full.indices) (F.bins) T L' (𝕍.middle.row) (𝕍.start.row) (𝕍.finish.row) ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Bin.indices (Trio.full ((F.portion (And.left (Trio.Views.lengths ha 𝕍))))))) ((Bin.indices (Trio.full ((F.portion (And.right (Trio.Views.lengths ha 𝕍))))))) t U μ β α₉ γ₉ p₉ r₉)))

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝘭₆" => (fun e₆ => Nonempty (Retain e₆ 𝘏₇ (fun j => e₆ j ∈ 𝘏₆) 𝘏₈ True ()) ∧ Prepared e₆ δ (fun j => e₆ j ∈ 𝘏₆) True 𝘦₂ 𝘦₄ T K L' h' t U β η ∧ Prepared e₆ δ (fun j => e₆ j ∈ 𝘏₆) True 𝘦₃ 𝘦₅ T K L' h' t U β η)
local notation "𝘭₇" => (scanDial e₉ 𝘦₂ T t β h')
local notation "𝘭₈" => (scanDial e₉ 𝘦₃ T t β h')

variable {C₇ : Finset C} {V₇ : X → Prop}
local notation "𝘯₄" => (fun y₇ => ∃ c₇ ∈ C₇, deepSite δ (𝑎₅ r c₇) y₇)
local notation "𝘯₅" => (mute δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ E₉)
local notation "𝘯₆" => (Road δ T 𝘦₄ 𝘯₅ 𝘪₂ 𝘯₄)
local notation "𝘯₇" => (Road δ T 𝘦₅ 𝘯₅ 𝘪₂ 𝘯₄)
local notation "𝘯₉" => (Fleet.rest (Subtype.val : ↥𝘧₅ → X) E₉)
variable [Nonempty ↥(((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c))] (F₇ : ((((Fleet δ (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T K L' h' ((F.cut j₁ false)) (𝕍.middle.row) ((F.cut j₂ true)) ((area (A.locate G o (4*w)) d) r c) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) (Subtype.val : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) → X))))
local notation "𝘰₃" => (F₇.place 𝘏₁ ∘ 𝘯₉)
local notation "𝘰₄" => (F₇.place 𝘏₂ ∘ 𝘯₉)
local notation "𝘰₅" => ((fun j => F₇.words j ∘ 𝘑₇) ∘ 𝘯₉)
local notation "𝘰₆" => ((fun j => F₇.words j ∘ 𝘑₈) ∘ 𝘯₉)

variable {H₈ : ℝ} {r₈ : ℕ}
local notation "𝘱₀" => (reachSize σ D₈ H₈)
local notation "𝘱₁" => (x ∈ 𝑎₅ 1 c)
local notation "𝘱₃" => (𝘱₀ ≤ ((r₈*(4*w):ℕ):ℝ))
local notation "𝘱₄" => (r₈+3 ≤ r)
local notation "𝘱₅" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘱₆" => (𝘒₃ ∘ 𝘑₈)

local notation "𝘳₀" => (m:ℝ)
local notation "𝘳₂" => (bulk 1 (r+1))
local notation "𝘳₅" => (𝘳₂*𝘳₀^2*𝘕₁)
local notation "𝘳₇" => (A.vertex G o (4*w))

local notation "𝘴₃" => (itinerary δ 𝒮₉ 𝒟₉ T L')
local notation "𝘴₅" => (𝘴₃ 𝘏₂ 𝘏₁)
local notation "𝘴₆" => (𝘴₃ 𝘏₂ 𝘏₃)

local notation "𝘶₀" => (((2*1+4)*(4*w):ℕ):ℝ)
local notation "𝘶₁" => (fun y₇ => y₇ ∈ 𝑎₅ 2 c)
local notation "𝘶₂" => (Entry G 𝘦₄ 𝘱₅ 𝘯₆ 𝘭₇ m 𝘍₂ σ D₈ H₈ η Z₈ 𝘶₀ 𝘳₅ x p₉ 𝘶₁)
local notation "𝘶₃" => (Exit G 𝘦₅ 𝘱₆ 𝘯₇ 𝘭₈ m 𝘍₂ σ D₈ H₈ η Z₈ 𝘶₀ 𝘳₅ y p₉ 𝘶₁)
local notation "𝘶₄" => (b₉ c = 𝘳₇ c)
local notation "𝘶₅" => (Z₈+1 ≤ C₈*σ)
local notation "𝘶₆" => (fun b => p₉ b ∈ P₇ c)
local notation "𝘶₇" => (y ∈ 𝑎₅ 1 c)
local notation "𝘶₈" => (inBox G 𝘶₀ (b₉ c-x))

omit [Fintype I] [Nonempty ↥𝘏₆] [NeZero (cell K₃ ν)] in
theorem near_corner (h : 𝑮₅) (hx : 𝘱₁) (hb : 𝘶₄) : 𝘶₈ := by
  have he := A.inner G o h (center_covered G w (𝘳₇ c))
  exact A.fine G o h (r := 1) (by rw [hb,he]; exact in_area.mp hx) le_rfl

set_option maxHeartbeats 3200000 in
include F₇ in
theorem offers [Fintype C] (h : 𝘛₃) (hc : 𝘍₇) (hv : 𝘟₅) (ht : 𝘐₈)
    (hs : 𝘟₃) (hu : 𝘢₁) (he : c ∈ C₇) (hw : 𝘭₆ e₉)
    (hh : 𝘱₃) (hr : 𝘱₄) (hη : 12*η ≤ 1) (hb : 𝘶₄) (hz : 𝘶₅)
    (hp : ∀ b, 𝘶₆ b) (hx : 𝘱₁) (hy : 𝘶₇) (hm : z ∈ E₉)
    (h₁ : 𝘴₅ z x) (h₂ : 𝘴₆ z y) : 𝘶₂ ∧ 𝘶₃ := by
  have hg := h.season.short_gap hv.review.scale.broad
  have hn := A.seated_count o G 𝕍 ha h hc ht hu
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := A.rest_away (E₉ := E₉) o G 𝕍 ha F₇ h hc ht hs hg
  obtain ⟨s₁,s₂⟩ := A.rest_samples (E₉ := E₉) o G 𝕍 ha F₇ h hc hv ht hu hz
  have e₁ := (A.corridors (E₉ := E₉) o G 𝕍 ha F₇ h hc he hx hh hr hη hw).1
  have e₂ := (A.corridors (E₉ := E₉) o G 𝕍 ha F₇ h hc he hy hh hr hη hw).2
  exact ⟨⟨_,inferInstance,𝘰₃,𝘰₅,b₉ c,𝘧₅,e₁,s₁,A.near_corner o G h.mesh hx hb,
      a₁ x z ⟨1,by omega,hx⟩ hm h₁,hn,a₄,fun b hf => (a₃ _ ⟨2,by omega,hf⟩ (hp b)).1⟩,
    ⟨_,inferInstance,𝘰₄,𝘰₆,b₉ c,𝘧₅,e₂,s₂,A.near_corner o G h.mesh hy hb,
      a₂ y z ⟨1,by omega,hy⟩ hm h₂,hn,a₅,fun b hf => (a₃ _ ⟨2,by omega,hf⟩ (hp b)).2⟩⟩

end Atlas

end AH.Mosaic
