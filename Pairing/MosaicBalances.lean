module

public import Pairing.MosaicArrivals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two face counts at the observed billing periods -/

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
local notation "𝑮₅" => (Mesh (AH.side l) n (4*w))

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}

variable {Z : Type} [Fintype Z] {n' l' M A₀ A₁ L' h' : ℕ} {i : I}
    {E D₀ q p t U μ β ν η : ℝ} {D : Z → Bin n'}
    {S₀ P : Finset (AH.Coord n')} {V : Finset (Fin (AH.side n'))}
    {T : Record X (AH.side n')}
local notation "τ₆" => (β*scale t U)
local notation "N₆" => AH.side n'
local notation "σ₆" => samples δ t U μ β i N₆

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}

open Wick.Clock Collection

variable {b₀ K₀ : ℕ}

open Filter Topology
variable {A' q' W' : ℕ} {ξ : ℝ}
local notation "𝘌₁" => (Trio.runLength A' + 1)
local notation "𝘌₅" => (widthBound 𝑑₄ w (r+pad m+1) + 𝘌₁)

variable {v K₃ : ℝ}
local notation "w₉" => (4*(4*cell K₃ ν):ℕ)

variable {N : ℕ}
local notation "𝘍₆" => (Trio.Conditions δ t U μ β ν η 256 q' W' 300 𝘌₅ m')

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘎₆" => (tighten (tighten p))
local notation "𝘏₁" => 𝕍.start.row
local notation "𝘏₃" => 𝕍.finish.row

local notation "𝘑₀" => (F.bins (𝕍.start.post,some false))
local notation "𝘑₂" => (F.bins (𝕍.finish.post,some false))

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning
local notation "𝘔₀" => (Coupled K₃ ν v m)
local notation "𝘕₀" => (𝑑₄ = 2 ∨ 𝑑₄ = 3)

open Census.Face

variable [NeZero (cell K₃ ν)]
local notation "𝘖₈" => alarm G 𝜋₅ d (r+1) K₃ ν 𝘑₀ 𝘏₁ true
local notation "𝘖₉" => alarm G 𝜋₅ d (r+1) K₃ ν 𝘑₂ 𝘏₃ false
local notation "𝘗₀" => (fun T₇ => combineSets (𝘖₈ T₇) (𝘖₉ T₇))
local notation "𝘗₃" => (baseDensity I K₃ ν)
local notation "𝘗₄" => (readDelay (𝑑₄:ℝ) (𝘗₃/10^20))
local notation "𝘗₅" => (readings G w₉ t U μ β 𝘗₃ i N₆)
local notation "𝘗₆" => (ScaledMass δ t U μ β i N₆)
local notation "𝘗₇" => (cell K₃ ν:ℝ)
local notation "𝘗₉" => ((4/3)/(q':ℝ) ≤ 𝘗₄)
local notation "𝘘₄" => (16*reserve 1 (r+1) ≤ 𝘎₆^(r+1+1)*𝘗₇)

include ha in
set_option maxHeartbeats 1200000 in
theorem balances [Fintype C] (h : 𝑮₅) (hg : Growth d 1) (hm : 𝘔₀) (he : w = w₉)
    (hi : 𝘕₀) (h₁ : 𝘗₆) (hn : N₆ = l'+l') (hr : 𝘗₅)
    (hd : 𝘍₆) (ht : 𝘗₉) (hs : 𝘘₄) :
    Rare ((σ₆).law h₁.positive) d 𝘗₀ (tighten p) := by
  have hd₀ : 0 ≤ τ₆ := by
    have := hd.hop; have := hd.pair; have := hd.temp
    unfold AH.scale; positivity
  have hq (x : Trio.Slot p₀) := (ha.ticks_le hd₀ hd.fast x).trans ht
  have hl (x : Trio.Slot p₀) : 0 < (F.bins x).len :=
    lt_of_lt_of_le (Nat.mul_pos (by decide) F.pos) (F.length_bound x).1
  subst w
  have h₂ (x : Trio.Slot p₀) := A.rare G o h A.measure (fun _ _ => le_rfl) hg
    (by decide) h₁ hm.cold hi hr hn (hl x) (hq x) (sq_nonneg _) hs
  exact (h₂ (𝕍.start.post,some false) 𝘏₁ true).union (h₂ (𝕍.finish.post,some false) 𝘏₃ false) (sq_nonneg _)

end Atlas

end AH.Mosaic
