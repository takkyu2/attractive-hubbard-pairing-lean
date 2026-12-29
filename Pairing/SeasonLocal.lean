module

public import Pairing.SeasonHalo
public import Pairing.RideLocalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spatial cuts of the stock with one spare cell for an adjacent leg -/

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

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}
local notation "𝘨₄" => (α₉ j₉)

local notation "𝘨₆" => (fun c₇ => c₇ ∉ 𝘏₄ T ∧ c₇ ∉ 𝘤₇ T)

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}
local notation "𝘩₀" => (stripTimes m' k' (Fin.val 𝘏₁) (Fin.val 𝘏₃))
local notation "𝘩₂" => (6*r₇+4100 ≤ pad m)
local notation "𝘩₃" => (3*r₇+4096)
local notation "𝘩₆" => (bandOf m' k')
local notation "𝘩₈" => (AH.rad (𝘩₆ τ₇-v₇) < 4096)
local notation "𝘩₉" => (𝘩₃+(2*r₇+1)+r₇)

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₀" => (fun x₇ => ∃ j : κ₉, d (𝜋₅ (α₉ j)) (𝜋₅ x₇) ≤ 𝘩₃)
local notation "𝘪₁" => (closeStock δ 𝒮₉ 𝒟₉ T L' t U μ β 𝘪₀)
local notation "𝘪₃" => (fun j => α₉ j ∈ 𝘙₄ T (c₉ j))
local notation "𝘪₄" => (𝘩₃+(2*r₇+1))

omit [Fintype κ₉] [NeZero w] [NeZero (cell K₃ ν)] in
theorem stock_range (h : 𝑮₅) (hs : s₇ ∈ 𝘪₁) :
    ∃ j, d (𝜋₅ (α₉ j)) (𝜋₅ s₇.site) ≤ 𝘪₄ := by
  rcases closeStock.reach hs with ⟨j,hj⟩|⟨x',⟨j,hj⟩,he⟩
  · exact ⟨j,hj.trans (Nat.le_add_right ..)⟩
  have ha : d (𝜋₅ x') (𝜋₅ s₇.site) ≤ 1 := by
    rcases he with he|he
    · exact A.step G o h _ _ he
    rw [A.measure.symm]
    exact A.step G o h _ _ he
  exact ⟨j,(A.measure.tri _ _ _).trans ((Nat.add_le_add hj ha).trans (by omega))⟩

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

theorem space_bound [Fintype C] (h : 𝘛₃) (hr : 𝘩₂) (x : X) :
    (univ.filter fun y => d (𝜋₅ x) (𝜋₅ y) ≤ 𝘩₉).card ≤ 𝘍₂ := by
  refine le_trans (card_le_card ?_) (A.area_budget (r := r) (m := m) o G h.mesh h.growth (𝜋₅ x))
  intro y hy
  exact in_area.mpr ((A.measure.symm ..).trans_le
    (le_trans (show d (𝜋₅ x) (𝜋₅ y) ≤ 𝘩₉ from (mem_filter.mp hy).2) (by omega)))

omit [Fintype κ₉] [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in
theorem tight_buffer [Fintype C] (h : 𝘛₃) (hf : 𝘐₇) (hc : 𝘍₇) (ht : ∀ j, 𝘨₆ (c₉ j)) (hr : 𝘩₂)
    (hx : ∀ j, 𝘪₃ j) (hy : d (𝜋₅ 𝘨₄) (𝜋₅ y) ≤ 𝘩₃) (hj : v₇ ∈ 𝘩₀) (hd : 𝘩₈) :
    Pulse.through 𝘪₁ (τ₇,y) :=
  closeStock.through (A.buffered o G 𝕍 ha h hf hc (ht j₉) hr (hx j₉) hy hj hd) ⟨j₉,hy⟩

end Atlas

end AH.Mosaic
