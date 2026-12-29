module

public import Pairing.SeasonFleet
public import Pairing.RideEnlist
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Each enrolled initial site certifies a canonical label on the whole observation -/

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
local notation "x₀" => (m:ℝ)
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
local notation "𝘎₆" => (tighten (tighten p))
local notation "𝘎₉" => Parcel.blot δ (𝑎₅ B₉) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved 𝘎₄ 𝘎₀
local notation "𝘏₀" => (fun s₇ T₇ x₇ => obstruction 𝘎₉ T₇ x₇ ∨ escape I (𝑎₅ r) (𝑎₅ (r+pad m)) (𝑎₅ B₉) F j₁ j₂ s₇ L' T₇ x₇)
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row
local notation "𝘏₄" => tripleSet (𝘏₀ 𝘏₁) (𝘏₀ 𝘏₂) (𝘏₀ 𝘏₃)

local notation "𝘏₆" => (𝑎₅ B₉ c)
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)
local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face
local notation "𝘕₉" => (A.vertex G o (4*w))

variable [NeZero (cell K₃ ν)]

local notation "𝘘₅" => (itinerary δ 𝒮₉ 𝒟₉ T L' 𝘏₁ 𝘏₃)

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
local notation "𝘤₉" => (c ∉ 𝘤₇ T)

open Heat.Motion.Passage
variable {τ₇ : Stamp (AH.side n') (Sweep.width X I)}

local notation "𝘦₀" => (F.portion (And.left (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₁" => (F.portion (And.right (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₂" => (Bin.indices (Trio.full 𝘦₀))
local notation "𝘦₃" => (Bin.indices (Trio.full 𝘦₁))

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}
local notation "𝘨₀" => (rideEnd δ 𝒮₉ 𝒟₉ L' 𝘏₁ 𝘏₂ T)
local notation "𝘨₁" => (Boarded δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ 𝘦₂ 𝘦₃ t U μ β α₉ γ₉ p₉ r₉)
local notation "𝘨₃" => (γ₉ (r₉ j₉))
local notation "𝘨₄" => (α₉ j₉)

omit [Fintype κ₉] [Fintype Ω₉] [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

theorem boarding [Fintype C] (h : 𝘛₃) (hf : 𝘐₇) (hc : 𝘍₇) (ht : 𝘐₈) (hs : 𝘤₉)
    (hx : 𝘨₄ ∈ 𝘙₄ T c) (hy : 𝘨₃ = 𝘙₂ T 𝘨₄) :
    𝘨₁ j₉ (𝘨₀ 𝘨₄) := by
  let _ : Nonempty ↥𝘏₆ := (A.area_live G o h.mesh A.measure B₉ c).to_subtype
  obtain ⟨F₇⟩ := A.launch o G 𝕍 ha h hf hc ht
  obtain ⟨g₂,g₃,e₁,e₂,_,_⟩ := Run.serial A G 𝕍 ha h hc
  obtain ⟨m₁,_,m₃⟩ := 𝕍.clocks ha
  have hW := A.in_home (c := c) (m := m) (r := r) o G h.mesh
  have ht₁ : T 𝘏₁ = none := (A.safe o G 𝕍 ht).2.free _ (by simp [Trio.Views.rows])
  have ht₂ : T 𝘏₃ = none := (A.safe o G 𝕍 ht).2.free _ (by simp [Trio.Views.rows])
  have hx₀ : 𝘨₄ ∈ 𝑎₅ r c := in_area.mpr (mem_filter.mp hx).2.1
  have hx₁ : 𝘨₄ ∈ 𝘏₉ := area_mono (Nat.le_add_right ..) hx₀
  have hp : 𝘘₅ 𝘨₄ 𝘨₃ := by
    rw [hy]
    exact (A.named (p := 𝘎₆) o G 𝕍 ha h.mesh h.growth h.season.regime hc hf ht hx).1
  obtain ⟨j,hj,hj',hm,_⟩ := F₇.passenger hW g₂ g₃ m₁ m₃ ht₁ ht₂ hx₀ hx₁ hp
  have hy₁ := (F₇.call (j₀ := j) m₃ ht₂ (g₃.lo.trans_le g₃.order) g₃.hi hW).2.2
  rw [hj'] at hy₁
  rw [ride_end hm]
  exact F₇.enlist (j₀ := j) hW g₂ g₃ e₁ e₂ hj.symm hj'.symm ht₂ hm hp
    (A.port_at o G 𝕍 ha h hf hc ht hs hx₁ (.inl rfl))
    (A.port_at o G 𝕍 ha h hf hc ht hs hy₁ (.inr (.inr rfl)))

end Atlas

end AH.Mosaic
