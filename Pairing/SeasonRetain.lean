module

public import Pairing.SeasonOriginBack
public import Pairing.SeasonFaces
public import Pairing.StaticLeg

/-! # Unregistered short arrivals were already admissible in the anchor record -/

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

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face
local notation "𝘕₉" => (A.vertex G o (4*w))

variable [NeZero (cell K₃ ν)]

local notation "𝘙₁" => (inbound G 𝘕₉ w 𝒮₉ 𝒟₉ L' 𝑓₉ 𝑔₉ 𝘏₃ (𝑎₅ (r+pad m)) (𝑎₅ B₉) 𝘑₆ (b₄*σ))
local notation "𝘙₂" => (rideEnd δ 𝒮₉ 𝒟₉ L' 𝘏₁ 𝘏₃)
local notation "𝘙₃" => (admitted δ 𝒮₉ 𝒟₉ L' 𝘏₁ 𝘏₃ 𝜋₅ 𝘙₁)
local notation "𝘙₄" => (origins I 𝜋₅ d r 𝘏₁ 𝘙₂ 𝘙₃)
local notation "𝘙₅" => (occupied I 𝘏₁)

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
local notation "𝘦₄" => (F.bins ∘ 𝘑₇)
local notation "𝘦₅" => (F.bins ∘ 𝘑₈)
local notation "𝘦₆" => (𝘥₅ 𝘏₁)
local notation "𝘦₇" => (𝘥₅ 𝘏₃)

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}
local notation "𝘩₁" => (stripTimes m' k' ℱ₉ ℛ₉)
local notation "𝘩₃" => (3*r₇+4096)
local notation "𝘩₆" => (bandOf m' k')

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₂" => (staticPool δ 𝒮₉ 𝒟₉ T L' 𝘏₂ (joinedBand 𝘦₂ 𝘦₃) E₉)
local notation "𝘪₆" => (𝘩₆ 𝘥₉)
local notation "𝘪₇" => (fun b => (𝘪₆,p₉ b))

variable {J₇ J₈ : Type}
local notation "𝘫₁" => (dilate t U)
local notation "𝘫₂" => (Pricing.root 𝘫₁)

variable (g₉ : ((Convoy δ (F.full.indices) (F.bins) T L' (𝕍.middle.row) (𝕍.start.row) (𝕍.finish.row) ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Bin.indices (Trio.full ((F.portion (And.left (Trio.Views.lengths ha 𝕍))))))) ((Bin.indices (Trio.full ((F.portion (And.right (Trio.Views.lengths ha 𝕍))))))) t U μ β α₉ γ₉ p₉ r₉)))

local notation "𝘮₀" => (𝜋₅ ∘ p₉)
local notation "𝘮₁" => (Veil.route d 𝘮₀)
local notation "𝘮₂" => (fun x₇ => ∃ j : κ₉, 𝘮₁ (𝜋₅ (α₉ j)) (𝜋₅ x₇) ≤ 𝘩₃)
local notation "𝘮₃" => (closeStock δ 𝒮₉ 𝒟₉ T L' t U μ β 𝘮₂)

variable {C₇ : Finset C} {V₇ : X → Prop}
local notation "𝘯₄" => (fun y₇ => ∃ c₇ ∈ C₇, deepSite δ (𝑎₅ r c₇) y₇)
local notation "𝘯₅" => (mute δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ E₉)
local notation "𝘯₆" => (Road δ T 𝘦₄ 𝘯₅ 𝘪₂ 𝘯₄)
local notation "𝘯₇" => (Road δ T 𝘦₅ 𝘯₅ 𝘪₂ 𝘯₄)

variable {H₈ : ℝ} {r₈ : ℕ}

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝘷₁" => (Table.Cells.mk (𝜋₅ ∘ α₉) (𝜋₅ ∘ γ₉) 𝘮₀ d 1 w₈)

variable [Fintype C] (h₉ : ((Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')))
local notation "𝘸₀" => (A.booths (T := T) (α₉ := α₉) (γ₉ := γ₉) (p₉ := p₉) (E₉ := E₉) (C₇ := C₇) (w₈ := w₈) (r₈ := r₈) o G 𝕍 ha h₉ e₈ r₉)
local notation "𝘸₃" => (Rules.table 𝘸₀ m σ D₈ H₈ η)

variable {ε₉ : ℝ} {k₉ : ℕ}

open AH.Label
variable {E₉' : Type} [Fintype E₉'] {src₉ dst₉ : E₉' → C}
    {k₈ N₇ N₈ d₇ : ℕ} {u₇ : ℝ}

variable {f₈ : Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))}
local notation "𝘽₉" => (ChecksOn 𝘸₃ T 𝘦₂ 𝘦₃ L' 𝘦₆ 𝘥₉ 𝘦₇ 𝘯₆ 𝘯₇ 𝘮₃ 𝘪₂ g₉.ports 𝘯₅ t U μ β η)

local notation "𝘾₂" => (Table.Recorder 𝘸₃ T 𝘦₂ 𝘦₃ t β)

variable {j₇ : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c))))}

open Pulse
variable {i₉ : κ₉} {f₉ : κ₉ → ((Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))))}
local notation "𝙃₆" => (terminals I α₉ γ₉ p₉ 𝘦₆ 𝘥₉ 𝘦₇)

variable {ϕ₉ : Z → Trio.Slot p₀} {u₉ : Word Z I}

variable {J₅ : ℕ} [NeZero J₅] {lot : Beacon.Bond m' X → Fin J₅}
    {q₅ q₆ : ℝ} {D₉ : ℕ} {ans : Beacon.Bond m' X → Prop}

local notation "𝙉₀" => (Beacon.length (m := m') G)
local notation "𝙉₁" => (Veil.route 𝙉₀ 𝘪₇)
local notation "𝙉₃" => (Finset.product 𝘩₁ (univ : Finset X))

local notation "𝙊₀" => (fun (g₈ : 𝘾₂) => Table.Recorder.inspection g₈ 𝙃₆ 𝘯₅ U μ i k' 𝙉₁ 𝘫₂ lot 𝙉₃ 𝜋₅ 𝘮₁ 𝘷₁ ans)
local notation "𝙊₁" => (fun (g₈ : 𝘾₂) => Table.Recorder.scene g₈ 𝘦₆ 𝘥₉ 𝘦₇ 𝘯₅ 𝘷₁ (𝙊₀ g₈) r₉ f₉)

variable {r₄ : κ₉ ≃ Ω₉} {f₄ : κ₉ → ((Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))))} {T₄ : Record X (AH.side n')}
local notation "𝙏₃" => (fun (g₈ : 𝘾₂) => Scene.accepted (𝙊₁ g₈) r₄ (AH.Label.shut κ₉) f₄)
local notation "𝙏₄" => (fun (g₈ : 𝘾₂) => Scene.full (𝙊₁ g₈) r₄ (AH.Label.shut κ₉) f₄)

local notation "𝘾₄" => (Fibre.line r₉ (fun _ => none))
local notation "𝘾₆" => (Table.weight 𝘸₃)
local notation "𝘾₇" => (Table.tolls 𝘸₃)
local notation "𝙄₆" => (fun f => Roll.Background.inside (Tolls.graph 𝘾₇) 𝘾₆ 𝘾₄ f univ)
local notation "𝙄₇" => (fun (g₈ : 𝘾₂) f => Table.Recorder.frame g₈ 𝙃₆ 𝘯₅ 𝘾₄ f univ)
local notation "𝙅₂" => (𝙄₆ f₉)
local notation "𝙎₂" => (univ.image α₉)

local notation "𝘬₀" => (univ.image g₉.atMid)

omit [NeZero (cell K₃ ν)] [NeZero J₅] in
set_option maxHeartbeats 5400000 in
include h₉ in
theorem retained_origin (hf : 𝘐₇) (hc : 𝘍₇) (hC : 𝘽₉) (g₈ : 𝘾₂)
    (hi : 𝙅₂) (hb : 𝙄₇ g₈ f₉ = T) (hE : E₉ ⊆ 𝘬₀) (ha' : 𝙏₃ g₈) (hw : 𝙏₄ g₈ = T₄)
    (ht : c ∉ 𝘏₄ T) (ht' : c ∉ 𝘏₄ T₄) (hx : x ∈ 𝘙₄ T₄ c)
    (ho : x ∈ 𝘙₅ T) (hn : x ∉ 𝙎₂) : x ∈ 𝘙₄ T c := by
  let _ : Nonempty ↥(𝑎₅ B₉ c) := (A.area_live G o h₉.mesh A.measure B₉ c).to_subtype
  obtain ⟨F₇⟩ := A.launch o G 𝕍 ha h₉ hf hc ht
  obtain ⟨g₂,g₃,_⟩ := Run.serial A G 𝕍 ha h₉ hc
  obtain ⟨m₁,_,m₃⟩ := 𝕍.clocks ha
  have hW := A.in_home (c := c) (m := m) (r := r) o G h₉.mesh
  have ht₁ : T 𝘏₁ = none := (A.safe o G 𝕍 ht).2.free _ (by simp [Trio.Views.rows])
  have ht₂ : T 𝘏₃ = none := (A.safe o G 𝕍 ht).2.free _ (by simp [Trio.Views.rows])
  have hy : x ∈ 𝑎₅ r c := in_area.mpr (mem_filter.mp hx).2.1
  obtain ⟨j,hj⟩ := F₇.board m₁ ht₁ g₂.lo (g₂.order.trans g₂.hi) hy
    (area_mono (Nat.le_add_right ..) hy) (mem_filter.mp ho).2
  have h₁ := F₇.call (j₀ := j) m₁ ht₁ g₂.lo (g₂.order.trans g₂.hi) hW
  have h₂ := F₇.call (j₀ := j) m₃ ht₂ (g₃.lo.trans_le g₃.order) g₃.hi hW
  rw [hj] at h₁
  have he : j.val ∉ E₉ := by
    intro hz
    obtain ⟨k,hk,he⟩ := mem_image.mp (hE hz)
    have hm := (g₉.labels k).midway
    rw [he] at hm
    exact hn (mem_image.mpr ⟨k,hk,hm.origin h₁.1.back⟩)
  have ha₄ := (g₈.admissible (r := r₄) (w := AH.Label.shut κ₉) (f₀ := f₄)
    hC (.inl rfl) ha'.2).clear
  have hv := g₈.static_valid (r := r₄) (r' := r₉) (w := AH.Label.shut κ₉)
    (w' := AH.Label.shut κ₉) (f₀ := f₄) (f₁ := f₉) hC (.inl rfl) (.inl rfl) ha'.2 hi hb
  have hr : ReadRoute 𝘦₄ 𝘦₅ δ T₄ x (F₇.place 𝘏₃ j) p₉ none (F₇.pathway 𝘑₇ 𝘑₈ j) := by
    rw [← hw,← hj]
    exact F₇.remaining (j₀ := j) (S₀ := joinedBand 𝘦₂ 𝘦₃) hW g₂ g₃ he ha₄ hv
  refine A.origin_back o G 𝕍 ha ht hx (h₁.1.back.compose h₂.1)
    (A.scanned_end o G 𝕍 ha h₉ hf hc ht' hx hr) ?_
  rw [h₂.2.1]
  exact A.scanned_cost o G 𝕍 ha h₉ hf hc ht' hx hr

end Atlas

end AH.Mosaic
