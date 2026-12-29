module

public import Pairing.SeasonField
public import Pairing.SeasonRoute
public import Pairing.ScreenApply
public import Pairing.DriveControl
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The price, reconstruction and residual supply for one set of threshold answers -/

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

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒟₉" => F.bins
local notation "𝒮₉" => F.full.indices
local notation "ℱ₉" => F.offset
local notation "ℛ₉" => (F.offset+p₀*F.period-1)

open Wick.Clock Collection

variable {b₀ K₀ : ℕ}

open Filter Topology
variable {A' q' W' : ℕ} {ξ : ℝ}
local notation "𝘌₀" => (Trio.schedule A')
local notation "𝘌₂" => (Trio.periods A' q')
local notation "𝘌₃" => (Trio.bottom q' W')

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)
local notation "𝘍₂" => (budget 𝑑₄ w B₉)

variable {N : ℕ}

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₂" => 𝕍.middle.row
local notation "𝘏₃" => 𝕍.finish.row

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face

variable [NeZero (cell K₃ ν)]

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
local notation "𝘩₀" => (stripTimes m' k' (Fin.val 𝘏₁) (Fin.val 𝘏₃))
local notation "𝘩₁" => (stripTimes m' k' ℱ₉ ℛ₉)
local notation "𝘩₃" => (3*r₇+4096)
local notation "𝘩₆" => (bandOf m' k')

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₂" => (staticPool δ 𝒮₉ 𝒟₉ T L' 𝘏₂ (joinedBand 𝘦₂ 𝘦₃) E₉)
local notation "𝘪₄" => (𝘩₃+(2*r₇+1))
local notation "𝘪₆" => (𝘩₆ 𝘥₉)
local notation "𝘪₇" => (fun b => (𝘪₆,p₉ b))
local notation "𝘪₉" => (𝘌₂*3)

variable {J₇ J₈ : Type}
local notation "𝘫₁" => (dilate t U)
local notation "𝘫₂" => (Pricing.root 𝘫₁)

variable (g₉ : ((Convoy δ (F.full.indices) (F.bins) T L' (𝕍.middle.row) (𝕍.start.row) (𝕍.finish.row) ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Bin.indices (Trio.full ((F.portion (And.left (Trio.Views.lengths ha 𝕍))))))) ((Bin.indices (Trio.full ((F.portion (And.right (Trio.Views.lengths ha 𝕍))))))) t U μ β α₉ γ₉ p₉ r₉)))

local notation "𝘮₀" => (𝜋₅ ∘ p₉)
local notation "𝘮₁" => (Veil.route d 𝘮₀)
local notation "𝘮₂" => (fun x₇ => ∃ j : κ₉, 𝘮₁ (𝜋₅ (α₉ j)) (𝜋₅ x₇) ≤ 𝘩₃)
local notation "𝘮₃" => (closeStock δ 𝒮₉ 𝒟₉ T L' t U μ β 𝘮₂)
local notation "𝘮₈" => (3*𝘍₂)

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
local notation "𝘾₄" => (Fibre.line r₉ (fun _ => none))
local notation "𝘾₆" => (Table.weight 𝘸₃)
local notation "𝘾₇" => (Table.tolls 𝘸₃)

variable {j₇ : ↥((seated I (((area (A.locate G o (4*w)) d) ((r+pad m+1+1)) c)) (F.full.indices) (F.bins) T L' ((F.cut j₁ false)) ((F.cut j₂ true)) (𝕍.middle.row) (((area (A.locate G o (4*w)) d) (r+pad m) c))))}

open Pulse
variable {i₉ : κ₉} {f₉ : κ₉ → ((Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))))}
local notation "𝙃₆" => (terminals I α₉ γ₉ p₉ 𝘦₆ 𝘥₉ 𝘦₇)

local notation "𝙄₆" => (fun f => Roll.Background.inside (Tolls.graph 𝘾₇) 𝘾₆ 𝘾₄ f univ)
local notation "𝙄₇" => (fun (g₈ : 𝘾₂) f => Table.Recorder.frame g₈ 𝙃₆ 𝘯₅ 𝘾₄ f univ)

local notation "𝙅₂" => (𝙄₆ f₉)

local notation "𝙆₀" => (2*Rules.moves I m σ)
local notation "𝙆₁" => (2*r₈)
local notation "𝙆₂" => (3*budget 𝑑₄ w (B₉+𝙆₁))
local notation "𝙆₃" => (𝙆₂*𝙆₀+𝙆₂*𝙆₀)
local notation "𝙆₄" => (K+𝙆₃)
local notation "𝙆₅" => ((2:ℝ)^𝙆₃*𝘌₀)

variable {ϕ₉ : Z → Trio.Slot p₀} {u₉ : Word Z I}
local notation "𝙇₆" => (CheckedFields 𝘸₃ T 𝘦₂ 𝘦₃ 𝘯₅ 𝜋₅ 𝘮₁ 𝙆₁ 𝙆₀ 𝙆₄ L' 𝘍₂ t U β η 𝙆₅)

variable {J₅ : ℕ} [NeZero J₅] {lot : Beacon.Bond m' X → Fin J₅}
    {q₅ q₆ : ℝ} {D₉ : ℕ} {ans : Beacon.Bond m' X → Prop}
local notation "𝙈₀" => (Yard 𝘸₃ T 𝘦₂ 𝘦₃ L' 𝘦₆ 𝘥₉ 𝘦₇ 𝘮₃ 𝘪₂ t U μ β η 𝜋₅ 𝘮₁ r₇ 𝘩₃ 𝘪₉ 𝘮₈ 𝘪₇ 𝘩₀ 𝘩₁ 𝒮₉ k' 𝘫₂ 𝘌₀)
local notation "𝙈₁" => (𝘮₈*𝘪₉+𝘮₈*𝙆₀+𝘮₈)
local notation "𝙈₂" => (2*(𝘪₄+1))
local notation "𝙈₃" => (Pricing.threshold q₅ 𝙈₂ k₈)
local notation "𝙈₄" => (𝙈₂+8)
local notation "𝙈₅" => (Pricing.Calibrated 𝑑₄ 𝙈₁ 𝘮₈ 𝘍₂ 𝙆₀ 𝙆₄ 𝙈₂ k₈ 𝘌₀ 𝙆₅ η 𝘌₃ q₅ 𝘫₁)
local notation "𝙈₆" => (Pricing.fee 𝑑₄ 𝙈₁ 𝘮₈ 𝘍₂ 𝙆₀ 𝙆₄ 𝘌₀ 𝙆₅ η 𝘫₁ (dt (AH.side n')*(β*U/2)))
local notation "𝙈₇" => (𝙈₆ ≤ 𝙈₃)
local notation "𝙈₈" => (Socket.Margin q₅ 𝘫₂ 𝘫₁ 𝙈₃ 𝙈₂ k₈)
local notation "𝙈₉" => (spacetime δ t U μ β i T)

local notation "𝙉₀" => (Beacon.length (m := m') G)
local notation "𝙉₁" => (Veil.route 𝙉₀ 𝘪₇)
local notation "𝙉₂" => (Beacon.readLevel (n := n') δ t U μ β 𝘫₂ 𝘫₁ i k' 𝙉₁)
local notation "𝙉₃" => (Finset.product 𝘩₁ (univ : Finset X))
local notation "𝙉₄" => (fun z : Beacon.Label m' X => 𝜋₅ (Prod.snd z))
local notation "𝙉₅" => (Veil.Lens.impact 𝘮₁ 𝙉₀ 𝙉₄ 𝙉₃ (𝙈₄+1) D₉ q₆ 𝙉₂)
local notation "𝙉₆" => (𝙉₅ (T,lot))
local notation "𝙉₇" => (univ.biUnion (fun j => labels 𝘩₁ 𝜋₅ 𝘮₁ (𝜋₅ (α₉ j)) (𝘪₄+1)))
local notation "𝙉₈" => (fun z => 𝙉₂ T z ≤ Veil.Gate.tick (lot z))

local notation "𝙊₀" => (fun (g₈ : 𝘾₂) => Table.Recorder.inspection g₈ 𝙃₆ 𝘯₅ U μ i k' 𝙉₁ 𝘫₂ lot 𝙉₃ 𝜋₅ 𝘮₁ 𝘷₁ ans)
local notation "𝙊₁" => (fun (g₈ : 𝘾₂) => Table.Recorder.scene g₈ 𝘦₆ 𝘥₉ 𝘦₇ 𝘯₅ 𝘷₁ (𝙊₀ g₈) r₉ f₉)
local notation "𝙊₂" => (fun (g₈ : 𝘾₂) => Scene.Screened (𝙊₁ g₈) δ t U μ β i p₉ 𝘥₉ T 𝘮₁ 𝙈₂ 𝘫₂ 𝘫₁ 𝙈₃ 𝙉₆)
local notation "𝙊₃" => (fun c c' => d c c'+1 < D₉)
local notation "𝙊₄" => (fun z y => 𝙉₈ (z,y) ↔ ans (z,y))
local notation "𝙊₅" => (1/𝘫₂ ≤ q₆^(1+4:ℕ))
local notation "𝙊₆" => (r₇ = 𝙆₁)
local notation "𝙊₇" => (Matrix.det 𝙈₉ ≠ 0)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 7300000 in
theorem fare (hc : 𝘽₉) (hY : 𝙈₀) (hf : 𝙇₆) (g₈ : 𝘾₂)
    (ha' : 𝙅₂) (hb' : 𝙄₇ g₈ f₉ = T) (hm : 𝙊₇)
    (hs : 𝙈₅) (he : 𝙈₇) (ha₀ : ∀ z ∈ 𝙉₃, ∀ y, 𝙊₄ z y)
    (hp : ∀ z ∈ 𝙉₇, ∀ y, ans (z,y)) (hq : 0 ≤ q₆) (hu : q₆ ≤ 1)
    (hs' : 𝙊₅) (hr : 𝙊₆) (hd : ∀ c c', 𝙊₃ c c') : 𝙈₈ ∧ 𝙊₂ g₈ := by
  subst r₇
  refine g₈.screened (grid₀ := G) (i₀ := i) (board := 𝘷₁) (lot := lot) (ans := ans)
    (f₁ := f₉) (r' := r₉) (r₇ := 1) (r₆ := 2*((3*𝙆₁+4096+(2*𝙆₁+1))+1)+8)
    hc hY hf ?_ h₉.gap ha' hb' hm (fun _ => rfl) le_rfl hs he ha₀ board_subset hp le_rfl
    hq hu hs' ?_ ?_
  · exact fun _ h => A.routed_range o G h₉.mesh h
  · exact fun _ _ h => (Veil.direct 𝘮₀ d _ _).trans h
  exact fun _ _ _ => lt_of_le_of_lt (Nat.add_le_add_right (Veil.direct 𝘮₀ d _ _) _) (hd _ _)

end Atlas

end AH.Mosaic
