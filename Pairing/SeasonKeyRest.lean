module

public import Pairing.SeasonKeyRange
public import Pairing.ScanRestEnds
public import Pairing.SeasonOffers
import Mathlib.Tactic.Linarith

/-! # Expose a family of unselected paths around an elected endpoint -/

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

local notation "𝘤₄" => (slideTime 𝒮₉ (2*L'))
local notation "𝘤₅" => (fun y₇ => Bin.later (F.bins y₇) (2*L'))
local notation "𝘤₆" => Parcel.blot δ (𝑎₅ B₉) t U μ β η i G K L' h' k' 𝘤₄ 𝘤₅ ∅ 𝘎₄ 𝘎₀
local notation "𝘤₇" => (fun T₇ => univ.filter (obstruction 𝘤₆ T₇))

open Heat.Motion.Passage
variable {τ₇ : Stamp (AH.side n') (Sweep.width X I)}
local notation "𝘥₅" => (pinSlot X I)

local notation "𝘦₀" => (F.portion (And.left (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₁" => (F.portion (And.right (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₂" => (Bin.indices (Trio.full 𝘦₀))
local notation "𝘦₃" => (Bin.indices (Trio.full 𝘦₁))
local notation "𝘦₄" => (F.bins ∘ 𝘑₇)
local notation "𝘦₅" => (F.bins ∘ 𝘑₈)

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}

variable {J₇ J₈ : Type}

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

local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)

local notation "𝘱₀" => (reachSize σ D₈ H₈)
local notation "𝘱₄" => (r₈+3 ≤ r)
local notation "𝙀₀" => (b₄*σ ≤ D₈*σ)
local notation "𝙀₁" => (2*(b₄*σ) < H₈*σ)
local notation "𝘱₅" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘱₆" => (𝘒₃ ∘ 𝘑₈)
local notation "𝘥₇" => (𝘥₅ 𝑓₉)
local notation "𝘥₈" => (𝘥₅ 𝑔₉)
local notation "𝘨₆" => (fun c₇ => c₇ ∉ 𝘏₄ T ∧ c₇ ∉ 𝘤₇ T)

variable {allow : X → X → Option Bool → Prop}

variable {H₀ : Header X n' m'} {U₀ : RawKey X n'} {G₀ : Finset X}
local notation "𝚂₇" => (endpointJudge (m := m') G 𝘦₄ 𝘦₅ 𝘦₂ 𝘦₃ p₉ 𝘱₅ 𝘱₆ t β h' 𝜋₅ d w₈ 𝘚₀ (α₇ χ₇) m σ D₈ H₈ η)

local notation "𝚅₁" => (𝑎₅ r c)

variable {r₉ : ℕ}
local notation "𝚆₉" => (keyZone 𝜋₅ d r₉ G₀)

local notation "𝚈₁" => (Set.range α₉,Set.range γ₉,T₄)
local notation "𝚈₃" => (keyFlux I 𝘏₁ 𝘏₃ 𝚈₁)
local notation "𝚈₅" => (fixedMoves δ (blankRecord T) 𝘥₇ 𝘥₈ 𝚈₃ 𝚆₉)
local notation "𝚈₆" => (traceBits I T₄)
local notation "𝚈₇" => (Road δ (blankRecord T) 𝘦₄ 𝚈₆ 𝚈₅ 𝚆₉)
local notation "𝚈₈" => (Road δ (blankRecord T) 𝘦₅ 𝚈₆ 𝚈₅ 𝚆₉)

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
variable {e₇ : Ω₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝘱₁" => (x ∈ 𝑎₅ 1 c)

local notation "𝚌₂" => (endpointPermit 𝜋₅ d p₉ w₈ 𝘚₀ (α₇ χ₇) H₀)
local notation "𝚌₃" => (fullMenu 𝘦₄ 𝘦₅ 𝘦₂ 𝘦₃ (blankRecord T) p₉ 𝘱₅ 𝘱₆ t β h' 𝚌₂)
local notation "𝚌₅" => (𝚂₇ H₀ = RouteMenu.issued 𝚌₃ G m σ D₈ H₈ η)

variable {G₁ : Finset X}
local notation "𝚎₀" => (selectRaw 𝘦₄ 𝘦₅ δ p₉ (Prod.fst H₀) (𝚂₇ H₀) G₁ none T = 𝚈₁)
local notation "𝚎₁" => (Prod.fst H₀ = blankRecord T)

local notation "𝘧₅" => (seated I 𝘏₆ 𝒮₉ 𝒟₉ T L' 𝑓₉ 𝑔₉ 𝘏₂ 𝘏₉)
variable [Nonempty ↥(((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c))] (F₇ : ((((Fleet δ (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T K L' h' ((F.cut j₁ false)) (𝕍.middle.row) ((F.cut j₂ true)) ((area (A.locate G o (4*w)) d) r c) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) (Subtype.val : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c)))) → X))))
local notation "𝘴₃" => (itinerary δ 𝒮₉ 𝒟₉ T L')
local notation "𝘴₅" => (𝘴₃ 𝘏₂ 𝘏₁)
local notation "𝘴₆" => (𝘴₃ 𝘏₂ 𝘏₃)

local notation "𝚑₀" => (𝘱₀+𝘱₀+(𝘱₀+1+1) ≤ ((r₈*(4*w):ℕ):ℝ))
local notation "𝚑₁" => (fun y => inBox G 𝘱₀ (y-x))
local notation "𝚑₂" => (fun (E : Finset X) => Fleet.rest (Subtype.val : ↥𝘧₅ → X) E)
local notation "𝚑₃" => (fun (E : Finset X) => F₇.place 𝘏₁ ∘ 𝚑₂ E)
local notation "𝚑₄" => (fun (E : Finset X) => F₇.place 𝘏₂ ∘ 𝚑₂ E)
local notation "𝚑₅" => (fun (E : Finset X) => (fun j => F₇.words j ∘ 𝘑₇) ∘ 𝚑₂ E)
local notation "𝚑₆" => (fun (E : Finset X) => (fun j => F₇.words j ∘ 𝘑₈) ∘ 𝚑₂ E)
local notation "𝚑₇" => (fun (E : Finset X) => Traffic.reflects 𝚈₇ δ (first 𝘦₄) 𝚑₁ (𝚑₃ E) (𝚑₅ E))
local notation "𝚑₈" => (fun (E : Finset X) => Traffic.reflects 𝚈₈ δ (first 𝘦₅) 𝚑₁ (𝚑₄ E) (𝚑₆ E))

omit [Fintype κ₉] [Fintype Ω₉] [NeZero (cell K₃ ν)] in
include h₉ in
set_option maxHeartbeats 5000000 in
theorem key_rest (hf : 𝘐₇) (hc : 𝘍₇) (ht : 𝘨₆ c)
    (he : 𝚎₁) (hk : 𝚎₀) (hD : 𝙀₀) (hH : 𝙀₁) (hx : 𝘱₁) (hh : 𝚑₀)
    (hr : 𝘱₄) (hz : ∀ y, 𝚑₁ y → 𝚆₉ y) : ∃ E, (fun (E : Finset X) => 𝚑₇ E ∧ 𝚑₈ E ∧ (fun (E : Finset X) => x ∈ Set.range α₉ → ∃ y ∈ E, 𝘴₅ y x) E ∧ (fun (E : Finset X) => x ∈ Set.range γ₉ → ∃ y ∈ E, 𝘴₆ y x) E) E := by
  obtain ⟨g₂,g₃,e₁,e₂,hb,_⟩ := Run.serial A G 𝕍 ha h₉ hc
  let _ : Nonempty _ := ⟨hb.choose⟩
  have hW := A.in_home (r := r) (m := m) (c := c) o G h₉.mesh
  have hy : 𝚅₁ ⊆ 𝘏₉ := area_mono (Nat.le_add_right ..)
  obtain ⟨hn,hp,hu,hl⟩ := A.site_supply o G 𝕍 ha h₉ hf hc ht
  obtain ⟨hm,hm'⟩ := A.scan_times (allow := 𝚌₂) (p₉ := p₉) (T := T) G 𝕍 ha h₉ hD hH
  have htest : 𝚌₅ := by unfold endpointJudge; rw [he]
  rw [he,htest] at hk
  obtain ⟨h₁,h₂⟩ := F₇.rest_ball hW g₂ g₃ e₁ e₂ Subtype.val_injective hy hn hp hk
    clock_blank clock_blank hm hu hl hm' hz (fun y h => A.depth o G h₉.mesh hx h hh hr)
  obtain ⟨h₃,h₄⟩ := F₇.rest_ends (z := x) hW g₂ g₃ hy hk clock_blank hm
    (fun y h => A.depth o G h₉.mesh hx h (by linarith only [hh,hm']) hr)
  obtain ⟨m₁,_,m₃⟩ := 𝕍.clocks ha
  have ht₁ : T 𝘏₁ = none := (A.safe o G 𝕍 ht.1).2.free _ (by simp [Trio.Views.rows])
  refine ⟨_,h₁,h₂,?_,?_⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := h₃ h
    exact ⟨_,hj,(F₇.call (j₀ := j) m₁ ht₁ g₂.lo (g₂.order.trans g₂.hi) hW).1⟩
  intro h
  obtain ⟨j,hj,rfl⟩ := h₄ h
  exact ⟨_,hj,(F₇.call (j₀ := j) m₃ hn (g₃.lo.trans_le g₃.order) g₃.hi hW).1⟩

end Atlas

end AH.Mosaic
