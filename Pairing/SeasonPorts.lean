module

public import Pairing.SeasonCoverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Protected readings, complete half-intervals and the one-step interior buffer -/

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

local notation "𝘏₅" => (z₀ = 𝘏₁ ∨ z₀ = 𝘏₂ ∨ z₀ = 𝘏₃)
local notation "𝘏₉" => (𝑎₅ (r+pad m) c)
local notation "𝘐₇" => (Trio.Focus j₁ j₂ q')
local notation "𝘐₈" => (c ∉ 𝘏₄ T)

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face

variable [NeZero (cell K₃ ν)]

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
local notation "𝘥₃" => (guardStock δ 𝒮₉ 𝒟₉ T L' t U μ β)
local notation "𝘥₅" => (pinSlot X I)
local notation "𝘥₆" => (IsPort δ 𝒮₉ 𝒟₉ T L' t U μ β)
local notation "𝘥₇" => (𝘥₅ 𝑓₉)
local notation "𝘥₈" => (𝘥₅ 𝑔₉)
local notation "𝘥₉" => (𝘥₅ 𝘏₂)

local notation "𝘦₀" => (F.portion (And.left (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₁" => (F.portion (And.right (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₂" => (Bin.indices (Trio.full 𝘦₀))
local notation "𝘦₃" => (Bin.indices (Trio.full 𝘦₁))
local notation "𝘦₆" => (𝘥₅ 𝘏₁)
local notation "𝘦₇" => (𝘥₅ 𝘏₃)
local notation "𝘦₈" => (Within X I 𝘦₂ 𝘦₆ 𝘥₉)
local notation "𝘦₉" => (Within X I 𝘦₃ 𝘥₉ 𝘦₇)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

include ha in
theorem port_at [Fintype C] (h : 𝘛₃) (hf : 𝘐₇) (hc : 𝘍₇) (ht : 𝘐₈) (hs : 𝘤₉)
    (hx : x ∈ 𝘏₉) (hu : 𝘏₅) : 𝘥₆ (𝘥₅ z₀,x) := by
  have hm := A.clear_faces o G 𝕍 hc ht hs hu (A.in_home o G h.mesh _ hx)
  obtain ⟨hl,hr,_⟩ := view_bounds 𝕍 hu 0
  exact hm.port (A.covered_at o G 𝕍 ha h hf hc ht hs hx (pins_strict X I hl) (pins_strict X I hr).le)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

include ha in
theorem through_at [Fintype C] (h : 𝘛₃) (hf : 𝘐₇) (hc : 𝘍₇) (ht : 𝘐₈) (hs : 𝘤₉)
    (hx : x ∈ 𝘏₉) (hl : 𝘥₇ < τ₇) (hr : τ₇ < 𝘥₈) : Pulse.through 𝘥₃ (τ₇,x) := by
  have hh : τ₇.val+1 ≤ (𝘥₈).val := hr
  let v₇ := (⟨τ₇.val+1,lt_of_le_of_lt hh (𝘥₈).isLt⟩ : Stamp (AH.side n') (Sweep.width X I))
  exact ⟨A.covered_at o G 𝕍 ha h hf hc ht hs hx hl hr.le,
    (v₇,x),A.covered_at o G 𝕍 ha h hf hc ht hs hx (hl.trans (by exact Nat.lt_succ_self _)) hh,rfl,rfl⟩

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

theorem houses_at [Fintype C] (h : 𝘛₃) (hf : 𝘐₇) (hc : 𝘍₇) (ht : 𝘐₈) (hs : 𝘤₉) (hx : x ∈ 𝘏₉) :
    encloses 𝘥₃ 𝘦₂ x ∧ encloses 𝘥₃ 𝘦₃ x := by
  have hv : 𝘦₈ ∧ 𝘦₉ := 𝕍.cover ha
  constructor
  · intro u₇ hu
    obtain ⟨hl,hr⟩ := (hv.1.exacts _).mp hu
    exact A.covered_at o G 𝕍 ha h hf hc ht hs hx
      ((pins_strict X I 𝕍.start.lower).trans_le hl)
      (hr.trans (pins_strict X I 𝕍.middle.upper)).le
  intro u₇ hu
  obtain ⟨hl,hr⟩ := (hv.2.exacts _).mp hu
  exact A.covered_at o G 𝕍 ha h hf hc ht hs hx
    ((pins_strict X I 𝕍.middle.lower).trans_le hl)
    (hr.trans (pins_strict X I 𝕍.finish.upper)).le

end Atlas

end AH.Mosaic
