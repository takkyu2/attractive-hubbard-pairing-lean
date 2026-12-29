module

public import Pairing.SeasonKeyStock
public import Pairing.SeasonRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Uniform grant per row and the data for reserving capacity at a cell -/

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

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}

variable {Z : Type} [Fintype Z] {n' l' M A₀ A₁ L' h' : ℕ} {i : I}
    {E D₀ q p t U μ β ν η : ℝ} {D : Z → Bin n'}
    {S₀ P : Finset (AH.Coord n')} {V : Finset (Fin (AH.side n'))}
    {T : Record X (AH.side n')}

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}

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

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}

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

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}

variable {J₇ J₈ : Type}

local notation "𝘮₀" => (𝜋₅ ∘ p₉)
local notation "𝘮₁" => (Veil.route d 𝘮₀)

variable {C₇ : Finset C} {V₇ : X → Prop}

variable {H₈ : ℝ} {r₈ : ℕ}

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝘷₁" => (Table.Cells.mk (𝜋₅ ∘ α₉) (𝜋₅ ∘ γ₉) 𝘮₀ d 1 w₈)

variable [Fintype C] (h₉ : ((Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')))

variable {ε₉ : ℝ} {k₉ : ℕ}

open AH.Label
variable {E₉' : Type} [Fintype E₉'] {src₉ dst₉ : E₉' → C}
    {k₈ N₇ N₈ d₇ : ℕ} {u₇ : ℝ}
local notation "𝘼₃" => (σ^𝑑₄)

variable {f₈ : Route X I ((F.bins ∘ ((Heat.Windows.first ((ha.partition (Trio.flank_eq 𝕍.room))))))) ((F.bins ∘ ((Heat.Windows.second ((ha.partition (Trio.flank_eq 𝕍.room)))))))}

open Pulse
variable {i₉ : κ₉}

variable {ϕ₉ : Z → Trio.Slot p₀} {u₉ : Word Z I}

variable {J₅ : ℕ} [NeZero J₅] {lot : Beacon.Bond m' X → Fin J₅}
    {q₅ q₆ : ℝ} {D₉ : ℕ} {ans : Beacon.Bond m' X → Prop}

variable {r₄ : κ₉ ≃ Ω₉} {T₄ : Record X (AH.side n')}

local notation "𝘱₀" => (reachSize σ D₈ H₈)
local notation "𝘱₃" => (𝘱₀ ≤ ((r₈*(4*w):ℕ):ℝ))
local notation "𝘳₀" => (m:ℝ)
local notation "𝘜₆" => (gapRadius I m σ)

variable {allow : X → X → Option Bool → Prop}

variable {H₀ : Header X n' m'} {U₀ : RawKey X n'} {G₀ : Finset X}

variable {r₉ : ℕ}

variable {e₉ : ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
variable {e₇ : Ω₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}
local notation "𝘸₂" => ((((2*w₈+4)*(4*w):ℕ):ℝ)+σ ≤ D₈*σ)

local notation "𝚋₁" => (A.keyRules (T := T) (T₄ := T₄) (α₉ := α₉) (γ₉ := γ₉) (p₉ := p₉) (G₀ := G₀) (w₈ := w₈) (r₈ := r₈) (r₉ := r₉) o G 𝕍 ha h₉ e₈ e₇)
local notation "𝚋₂" => (Rules.Map 𝚋₁ 𝜋₅ σ D₈ H₈ r₈)
local notation "𝚋₃" => (Rules.table 𝚋₁ m σ D₈ H₈ η)

variable {G₁ : Finset X}

local notation "𝘳₂" => (bulk 1 (r+1))
local notation "𝘶₀" => (((2*1+4)*(4*w):ℕ):ℝ)

local notation "𝚓₇" => (Rules.Stock 𝚋₁ m 𝘍₂ σ D₈ H₈ η Z₈ 𝘶₀ (𝘳₀^4))
local notation "𝚓₈" => (Table.Cells.permit 𝘷₁)

local notation "𝘳₃" => (64*physicalFactor K₃/v)
local notation "𝘳₄" => (2*𝘳₂*𝘳₃+2 ≤ 𝘳₀)
variable {c₁₀ c₁₁ : C}
local notation "𝘷₄" => (4*r₈+1)
local notation "𝘺₈" => (𝘶₀ + D₈*σ ≤ Z₈)
local notation "𝘻₂" => (2*(H₈*σ) ≤ AH.side l)
local notation "𝘻₃" => ((4/3)/(q':ℝ) ≤ η)
local notation "𝘻₄" => (Motion.Fits I m 𝘍₂ k₉ σ D₈ H₈ ε₉ η)
local notation "𝘻₅" => (Roomy I k₉ m σ D₈ H₈ ε₉ (𝘳₀^4))
local notation "𝘻₇" => (fun i j => 𝘜₆ < mileage G (α₉ j - α₉ i))
local notation "𝘻₈" => (fun i j => 𝘜₆ < mileage G (γ₉ j - γ₉ i))
local notation "𝘼₀" => (Table.frame 𝚋₃ 𝘷₁)
local notation "𝘼₁" => (Table.grant 𝚋₃ D₈)
local notation "𝘼₂" => (Table.top 𝚋₃)
local notation "𝘼₄" => (Frame.good 𝘼₀ 𝘼₃ 𝘼₁)
local notation "𝘼₅" => (Frame.Ready 𝘼₀ src₉ dst₉ 𝘮₀ 𝘮₁ 3 k₈ N₇ N₈ 𝘼₃ 𝘼₂ 𝘼₁ u₇)
local notation "𝘼₆" => (fun z₆ x₆ => Finset.card (univ.filter fun e => endCell src₉ dst₉ e z₆ = x₆) ≤ N₈)
local notation "𝘼₇" => (fun x₆ => Finset.card (univ.filter fun i => 𝜋₅ (α₉ i) = x₆) ≤ N₇)
local notation "𝘼₈" => (fun x₆ => Finset.card (univ.filter fun y => 𝜋₅ (γ₉ y) = x₆) ≤ N₇)
local notation "𝘼₉" => ((2 * AH.Fibre.Deck.Layout.cap 3 k₈ N₇:ℕ) * u₇ ≤ 1)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 3100000 in
theorem key_weight (hc : 𝘍₇) (hD : 1 ≤ D₈) (hH : 0 ≤ H₈) (he : 𝘸₂)
    (hh : 𝘱₃) (hη : 12*η ≤ 1) (hL : 𝘻₂) (hq : 𝘻₃)
    (hu : 𝘻₄) (hR : 𝘻₅) (hz : 𝘺₈) (hw : 1 ≤ w₈)
    (ht : ∀ j a, 𝚓₈ j a → 𝚓₇ j a) : ∀ j, 𝘼₄ j := by
  have hd := h₉.season.plan.dim
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hs : 0 < σ := by linarith only [h₉.season.large]
  have hv := (Nat.floor_le hs.le).trans (le_mul_of_one_le_left hs.le hD)
  obtain ⟨s₁,s₂,s₃⟩ := Run.intervals A G 𝕍 ha h₉ hc hL hq
  have hm : 𝚋₂ := A.key_map o G 𝕍 ha h₉ (zero_le_one.trans hD) hH he hh
  exact fun j => Rules.stocked 𝚋₁ hu s₁ s₂ hR hs hm hc.accuracy hη s₃ hv
    (by positivity : 0 ≤ 𝘶₀) hz hw (ht j)

omit [NeZero (cell K₃ ν)] in
set_option maxHeartbeats 3200000 in
theorem key_ready (hc : 𝘍₇) (hD : 1 ≤ D₈) (hH : 0 ≤ H₈) (he : 𝘸₂)
    (hh : 𝘱₃) (hL : 𝘻₂) (hq : 𝘻₃) (hu : 𝘻₄) (hR : 𝘻₅) (hn : 𝘳₄)
    (hx : ∀ i j, i ≠ j → 𝘻₇ i j) (hy : ∀ i j, i ≠ j → 𝘻₈ i j)
    (hed : ∀ e, d (src₉ e) (dst₉ e) ≤ d₇) (hd : ∀ z x, 𝘼₆ z x)
    (hw : 1+d₇ ≤ w₈) (ht : w₈ ≤ k₈) (hr : 𝘷₄ ≤ k₈)
    (hi : ∀ x, 𝘼₇ x) (hj : ∀ x, 𝘼₈ x)
    (hk : 1 ≤ k₉) (hε : 0 ≤ ε₉) (hp : Table.cheapEnough I ε₉ D₈ u₇)
    (hv : 0 ≤ u₇) (ha' : 𝘼₉) : 𝘼₅ := by
  have hdim := h₉.season.plan.dim
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hs : 0 < σ := by linarith only [h₉.season.large]
  obtain ⟨s₁,s₂,_⟩ := Run.intervals A G 𝕍 ha h₉ hc hL hq
  have hm : 𝚋₂ := A.key_map o G 𝕍 ha h₉ (zero_le_one.trans hD) hH he hh
  exact Rules.ready 𝚋₁ hu s₁ s₂ hR hs hm (h₉.growth.shortcut 𝘮₀) hed hd hw ht hr hi hj
    hx hy hk (h₉.season.both_load hn).2 hε hp hv ha'

end Atlas

end AH.Mosaic
