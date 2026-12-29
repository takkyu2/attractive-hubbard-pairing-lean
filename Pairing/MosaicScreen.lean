module

public import Pairing.MosaicGrant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Escape prices at the chosen physical threshold -/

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
local notation "N₆" => AH.side n'
local notation "σ₆" => samples δ t U μ β i N₆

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
local notation "𝘌₇" => (F.Aligned A' K q' W' m' k')

variable {v K₃ : ℝ}
local notation "B₉" => (r+pad m+1+1)
local notation "𝘍₁" => (Regime m w r A' ν p)
local notation "𝘍₂" => (budget 𝑑₄ w B₉)
local notation "𝘍₃" => (rimMax 𝑑₄ 𝘍₂ 𝘌₁)
local notation "𝘍₄" => (targetPrice p B₉)

variable {N : ℕ}
local notation "𝘍₅" => (Trio.Sampled δ (𝑎₅ B₉) t U μ β η 𝘍₄ i G A' K q' W' 𝘍₂ A₀ 𝘍₃ m' N₆)
local notation "𝘍₇" => (F.Timing δ t U μ β ν η 𝘌₀ 𝘌₃ 8 256 j₁ j₂ K L' h' 300 m' k' 𝘌₅)
local notation "𝘎₀" => (fun x => rimLabels δ m' k' ℱ₉ ℛ₉ (𝑎₅ B₉ x))
local notation "𝘎₁" => Parcel.blot δ (𝑎₅ B₉) t U μ β η i G K L' h' k' 𝒮₉ 𝒟₉ F.reserved V 𝘎₀
local notation "𝘎₃" => escape I (𝑎₅ r) (𝑎₅ (r+pad m)) (𝑎₅ B₉) F j₁ j₂ z₀ L'

set_option maxHeartbeats 900000 in
theorem screen [Fintype C] (h : 𝑮₅) (hg : Growth d 1)
    (z : 𝘍₁) (h₁ : 𝘍₅) (hn : N₆ = l'+l') (ha : 𝘌₇) (hc : 𝘍₇)
    (hl : 𝑓₉ ≤ z₀) (hr : z₀ ≤ 𝑔₉) (hv : F.rows V₆ ⊆ V) (hV : V.card ≤ A₀) :
    Rare ((σ₆).law h₁.mass.positive) d
      (fun T => univ.filter fun x => obstruction 𝘎₁ T x ∨ 𝘎₃ T x) p := by
  obtain ⟨hq,_,hp⟩ := target_spec z.price B₉
  exact A.physical_exit o G h z.space (A.area_budget o G h hg) le_rfl z.buffer z.time
    z.cold hg le_rfl (K₀ := r+2) (by omega) z.room z.price.le hq.le hp z.exits h₁ hn ha hc hl hr hv hV

end Atlas

end AH.Mosaic
