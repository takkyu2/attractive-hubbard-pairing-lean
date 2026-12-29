module

public import Pairing.SeasonTogether
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous closed support and exact reassembly of the original record -/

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
local notation "𝘌₃" => (Trio.bottom q' W')
local notation "𝘌₅" => (widthBound 𝑑₄ w (r+pad m+1) + 𝘌₁)

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)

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
local notation "𝘒₁" => (fun j => Bin.first (F.bins (𝘑₇ j)))
local notation "𝘒₂" => (fun j => Bin.first (F.bins (𝘑₈ j)))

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

variable {kind : CheckKind} {E₇ : ℝ} {P₇ : C → Finset X}

variable {D₈ : ℝ} {u₈ : ℕ}

variable {p₈ : ℝ}

local notation "𝘟₁" => (fun z₉ => A.issues o G 𝕍 ha (r := r) (m := m) (w := w) (i := i) (t := t) (U := U) (μ := μ) (β := β) (η := η) (L' := L') (h' := h') (σ := σ) (P₇ := P₇) (z₀ := z₉))
local notation "𝘟₂" => (trioSet (𝘟₁ 𝘏₁) (𝘟₁ 𝘏₂) (𝘟₁ 𝘏₃))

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
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

local notation "𝘨₇" => (fun j => α₉ j ∈ 𝘙₄ T (c₉ j) ∧ γ₉ (r₉ j) = 𝘙₂ T (α₉ j))

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}

variable {J₇ J₈ : Type}

variable (g₉ : ((Convoy δ (F.full.indices) (F.bins) T L' (𝕍.middle.row) (𝕍.start.row) (𝕍.finish.row) ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Bin.indices (Trio.full ((F.portion (And.left (Trio.Views.lengths ha 𝕍))))))) ((Bin.indices (Trio.full ((F.portion (And.right (Trio.Views.lengths ha 𝕍))))))) t U μ β α₉ γ₉ p₉ r₉)))
local notation "𝘬₀" => (univ.image g₉.atMid)

variable {C₇ : Finset C} {V₇ : X → Prop}
local notation "𝘯₅" => (mute δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ E₉)

variable {H₈ : ℝ} {r₈ : ℕ}
local notation "𝘱₀" => (reachSize σ D₈ H₈)
local notation "𝘱₃" => (𝘱₀ ≤ ((r₈*(4*w):ℕ):ℝ))
local notation "𝘱₄" => (r₈+3 ≤ r)

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

variable [Fintype C] (h₉ : ((Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')))
local notation "𝘸₀" => (A.booths (T := T) (α₉ := α₉) (γ₉ := γ₉) (p₉ := p₉) (E₉ := E₉) (C₇ := C₇) (w₈ := w₈) (r₈ := r₈) o G 𝕍 ha h₉ e₈ r₉)
local notation "𝘸₃" => (Rules.table 𝘸₀ m σ D₈ H₈ η)

local notation "𝘹₀" => (fun c₆ e₆ => Nonempty (Retain e₆ (Parcel.home (𝑎₅ B₉ c₆)) (fun j => e₆ j ∈ 𝑎₅ B₉ c₆) (fun _ => ()) True ()) ∧ Prepared e₆ δ (fun j => e₆ j ∈ 𝑎₅ B₉ c₆) True 𝘦₂ 𝘦₄ T K L' h' t U β η ∧ Prepared e₆ δ (fun j => e₆ j ∈ 𝑎₅ B₉ c₆) True 𝘦₃ 𝘦₅ T K L' h' t U β η)
local notation "𝘹₁" => (fun j => 𝘹₀ (c₉ j) (e₈ j))
local notation "𝘹₂" => (fun j => c₉ j ∈ C₇)
local notation "𝘹₃" => (fun j => c₉ j ∉ 𝘏₄ T)
local notation "𝘹₄" => (fun j => g₉.atMid j ∈ E₉)
local notation "𝘹₇" => (𝘨₇ j₉)
local notation "𝘹₈" => (𝘹₁ j₉)

local notation "𝘺₁" => (fun j a => p₉ a ∈ P₇ (c₉ j))

variable {ε₉ : ℝ} {k₉ : ℕ}

open AH.Label
variable {E₉' : Type} [Fintype E₉'] {src₉ dst₉ : E₉' → C}
    {k₈ N₇ N₈ d₇ : ℕ} {u₇ : ℝ}

variable {f₈ : Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))}

local notation "𝘾₀" => (E₉ = 𝘬₀)
local notation "𝘾₂" => (Table.Recorder 𝘸₃ T 𝘦₂ 𝘦₃ t β)
local notation "𝘾₃" => (Route X I 𝘦₄ 𝘦₅)
local notation "𝘾₄" => (Fibre.line r₉ (fun _ => none))
local notation "𝘾₅" => (fun j f => Table.weight 𝘸₃ j (𝘾₄ j) f ≠ 0)
local notation "𝘾₆" => (Table.weight 𝘸₃)
local notation "𝘾₇" => (Table.tolls 𝘸₃)

variable {j₇ : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c))))}

local notation "𝙀₀" => (b₄*σ ≤ D₈*σ)
local notation "𝙀₁" => (2*(b₄*σ) < H₈*σ)

local notation "𝙂₉" => (1 ≤ w₈)

open Pulse
variable {i₉ : κ₉} {f₉ : κ₉ → ((Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))))}
local notation "𝙃₀" => (actualTrip δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘑₇ 𝘑₈ 𝘦₂ 𝘦₃)
local notation "𝙃₁" => (𝙃₀ ∘ g₉.atMid)
local notation "𝙃₂" => (fun j => nearTrip 𝜋₅ d δ 𝘒₁ 𝘒₂ (α₉ j) (𝙃₁ j))
local notation "𝙃₆" => (terminals I α₉ γ₉ p₉ 𝘦₆ 𝘥₉ 𝘦₇)
local notation "𝙃₇" => (fun (g₈ : 𝘾₂) f => rider 𝙃₆ 𝘾₄ (Table.Recorder.parts g₈ 𝘾₄ f))
local notation "𝙃₈" => (fun j => Inked δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ (g₉.atMid j))

local notation "𝙄₆" => (fun f => Roll.Background.inside (Tolls.graph 𝘾₇) 𝘾₆ 𝘾₄ f univ)
local notation "𝙄₇" => (fun (g₈ : 𝘾₂) f => Table.Recorder.frame g₈ 𝙃₆ 𝘯₅ 𝘾₄ f univ)

local notation "𝙅₀" => (fun j => c₉ j ∉ 𝘟₂ T)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 5300000 in
theorem own_route (hf : 𝘐₇) (hc : 𝘍₇) (ht : 𝘹₃ j₉) (hs : 𝙅₀ j₉)
    (hx : 𝘹₇) (he : 𝘹₂ j₉) (hm : 𝘹₄ j₉) (hw : 𝘹₈) (hp : ∀ b, 𝘺₁ j₉ b)
    (hh : 𝘱₃) (hr : 𝘱₄) (hη : 12*η ≤ 1) (hg : 𝙂₉) (hD : 𝙀₀) (hH : 𝙀₁) :
    ∃ u : 𝘾₃, 𝘾₅ j₉ u ∧ Sigma.fst u = 𝙃₁ j₉ ∧ 𝙃₂ j₉ ∧
      ∀ (g₈ : 𝘾₂) (f : κ₉ → 𝘾₃), f j₉ = u → 𝙃₈ j₉ (𝙃₇ g₈ f j₉) := by
  let _ : Nonempty ↥(𝑎₅ B₉ (c₉ j₉)) := (A.area_live G o h₉.mesh A.measure B₉ _).to_subtype
  obtain ⟨F₈⟩ := A.launch o G 𝕍 ha h₉ hf hc ht
  obtain ⟨⟨h₁,h₂⟩,_⟩ := A.booth_cells o G 𝕍 ha h₉ hf hc ht hx
  obtain ⟨j,hj⟩ := A.aboard (j₉ := j₉) o G 𝕍 ha g₉ F₈ h₉ hc ht (area_mono (by omega) h₁)
  have hu := A.original_weight o G 𝕍 ha g₉ F₈ h₉ hf hc ht hs hx.1 h₂ hj he hm hw hp
    hh hr hη hg hD hH
  exact ⟨_,hu,A.exact_ride o G 𝕍 ha g₉ F₈ h₉ hc hj,
    A.actual_nearby o G 𝕍 ha g₉ F₈ h₉ hf hc ht hx.1 hj,
    A.actual_ink o G 𝕍 ha g₉ F₈ h₉ hc ht hj hu⟩

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 5300000 in
theorem reassemble (hf : 𝘐₇) (hc : 𝘍₇) (ht : ∀ j, 𝘹₃ j)
    (hx : ∀ j, 𝘨₇ j) (hr : 4 ≤ r) (hm : 𝘾₀)
    (hu : ∀ j, 𝘾₅ j (f₉ j) ∧ Sigma.fst (f₉ j) = 𝙃₁ j ∧ 𝙃₂ j ∧
      ∀ (g₈ : 𝘾₂) (f : κ₉ → 𝘾₃), f j = f₉ j → 𝙃₈ j (𝙃₇ g₈ f j)) :
    𝙄₆ f₉ ∧ ∀ g₈ : 𝘾₂, 𝙄₇ g₈ f₉ = T := by
  constructor
  · refine Tolls.allowed 𝘾₇ (r := r₉) (w := fun _ => none) (.inl rfl)
      (fun j _ => (hu j).1) ?_
    intro a _ b _ hne
    change Passage.joint δ 𝘒₁ 𝘒₂ (α₉ a) (α₉ b) (f₉ a).1 (f₉ b).1
    rw [(hu a).2.1,(hu b).2.1]
    exact A.actual_joint o G 𝕍 ha g₉ h₉ hf hc ht hx hr (fun j => (hu j).2.2.1) hne
  intro g₈
  have h₀ : ∀ j, 𝙃₈ j (𝙃₇ g₈ f₉ j) := fun j => (hu j).2.2.2 g₈ f₉ rfl
  change Pulse.paint I T (Pulse.overlay 𝘯₅ (𝙃₇ g₈ f₉) univ) = T
  subst E₉
  exact (Inked.overlay (ρ := g₉.atMid) h₀).2

end Atlas

end AH.Mosaic
