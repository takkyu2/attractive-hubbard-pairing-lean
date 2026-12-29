module

public import Pairing.SeasonYard
public import Pairing.SeasonFixed
public import Pairing.VeilSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Only three ordinary covering balls are needed after identifying the two ports -/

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

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒟₉" => F.bins
local notation "𝒮₉" => F.full.indices
local notation "𝑓₉" => (F.cut j₁ false)
local notation "𝑔₉" => (F.cut j₂ true)

open Wick.Clock Collection

variable {b₀ K₀ : ℕ}

open Filter Topology
variable {A' q' W' : ℕ} {ξ : ℝ}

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

open Heat.Motion.Passage
variable {τ₇ : Stamp (AH.side n') (Sweep.width X I)}

local notation "𝘦₀" => (F.portion (And.left (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₁" => (F.portion (And.right (Trio.Views.lengths ha 𝕍)))
local notation "𝘦₂" => (Bin.indices (Trio.full 𝘦₀))
local notation "𝘦₃" => (Bin.indices (Trio.full 𝘦₁))

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

local notation "𝘨₇" => (fun j => α₉ j ∈ 𝘙₄ T (c₉ j) ∧ γ₉ (r₉ j) = 𝘙₂ T (α₉ j))

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}
local notation "𝘩₂" => (6*r₇+4100 ≤ pad m)
local notation "𝘩₃" => (3*r₇+4096)
local notation "𝘩₉" => (𝘩₃+(2*r₇+1)+r₇)

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}
local notation "𝘪₄" => (𝘩₃+(2*r₇+1))

variable {J₇ J₈ : Type}
variable {M₇ : ((Table δ ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))))) κ₉ Ω₉ J₇ J₈))}

variable (g₉ : ((Convoy δ (F.full.indices) (F.bins) T L' (𝕍.middle.row) (𝕍.start.row) (𝕍.finish.row) ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room))))) ((Bin.indices (Trio.full ((F.portion (And.left (Trio.Views.lengths ha 𝕍))))))) ((Bin.indices (Trio.full ((F.portion (And.right (Trio.Views.lengths ha 𝕍))))))) t U μ β α₉ γ₉ p₉ r₉)))
local notation "𝘬₀" => (univ.image g₉.atMid)
local notation "𝘬₁" => (staticPool δ 𝒮₉ 𝒟₉ T L' 𝘏₂ (joinedBand 𝘦₂ 𝘦₃) 𝘬₀)
local notation "𝘬₂" => (mute δ 𝒮₉ 𝒟₉ T L' 𝘏₂ 𝘏₁ 𝘏₃ 𝘬₀)

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

local notation "𝘮₀" => (𝜋₅ ∘ p₉)
local notation "𝘮₁" => (Veil.route d 𝘮₀)
local notation "𝘮₂" => (fun x₇ => ∃ j : κ₉, 𝘮₁ (𝜋₅ (α₉ j)) (𝜋₅ x₇) ≤ 𝘩₃)
local notation "𝘮₃" => (closeStock δ 𝒮₉ 𝒟₉ T L' t U μ β 𝘮₂)
local notation "𝘮₄" => (Fixed δ T t U μ β 𝘮₃ 𝘬₁ g₉.ports L')
local notation "𝘮₅" => (InitialLaw 𝘮₃ 𝘬₁ g₉.ports 𝘬₂)
local notation "𝘮₆" => (fun b => 𝘮₂ (p₉ b))
local notation "𝘮₈" => (3*𝘍₂)

omit [Fintype κ₉] [NeZero w] [NeZero (cell K₃ ν)] in
theorem routed_range (h : 𝑮₅) (hs : s₇ ∈ 𝘮₃) :
    ∃ j, 𝘮₁ (𝜋₅ (α₉ j)) (𝜋₅ s₇.site) ≤ 𝘪₄ := by
  rcases closeStock.reach hs with ⟨j,hj⟩|⟨x',⟨j,hj⟩,he⟩
  · exact ⟨j,hj.trans (Nat.le_add_right ..)⟩
  have ha : d (𝜋₅ x') (𝜋₅ s₇.site) ≤ 1 := by
    rcases he with he|he
    · exact A.step G o h _ _ he
    rw [A.measure.symm]
    exact A.step G o h _ _ he
  have hu := (Veil.direct 𝘮₀ d _ _).trans ha
  exact ⟨j,((A.measure.route 𝘮₀).tri _ _ _).trans ((Nat.add_le_add hj hu).trans (by omega))⟩

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

theorem routed_size [Fintype C] (h : 𝘛₃) (hr : 𝘩₂) (x : X) :
    (univ.filter fun y => 𝘮₁ (𝜋₅ x) (𝜋₅ y) ≤ 𝘩₉).card ≤ 𝘮₈ := by
  have hz := A.area_le G o h.mesh (h.growth.shortcut 𝘮₀) B₉ (𝜋₅ x)
  refine le_trans (card_le_card ?_) (hz.trans ?_)
  · intro y hy
    exact in_area.mpr (((A.measure.route 𝘮₀).symm ..).trans_le
      (le_trans (show 𝘮₁ (𝜋₅ x) (𝜋₅ y) ≤ 𝘩₉ from (mem_filter.mp hy).2) (by omega)))
  unfold budget
  simp only [Nat.mul_one,one_mul,Nat.mul_assoc]
  omega

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 1500000 in

theorem routed_fixed (hx : ∀ j, 𝘨₇ j) (hr : r ≤ 𝘩₃) (hp : 𝘮₆ false) :
    𝘮₄ ∧ 𝘮₅ := by
  have hm := A.measure.route 𝘮₀
  apply g₉.localize (fun j => ⟨j,by rw [hm.self]; omega⟩)
  · intro j
    obtain ⟨hi,he⟩ := hx j
    refine ⟨j,(Veil.direct 𝘮₀ d _ _).trans ?_⟩
    rw [he,(mem_filter.mp hi).2.2.1]
    exact (show d (𝜋₅ (α₉ j)) (c₉ j) ≤ r from (mem_filter.mp hi).2.1).trans hr
  intro b
  obtain ⟨j,hj⟩ := hp
  have he : 𝘮₁ (𝜋₅ (p₉ false)) (𝜋₅ (p₉ b)) = 0 := Veil.pins 𝘮₀ A.measure false b
  exact ⟨j,(hm.tri _ _ _).trans ((Nat.add_le_add hj he.le).trans (Nat.add_zero _).le)⟩

end Atlas

end AH.Mosaic
