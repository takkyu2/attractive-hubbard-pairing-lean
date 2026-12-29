module

public import Pairing.MosaicRegime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choice of a single hopping threshold before fixing the grid and temperature -/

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
local notation "𝑮₅" => (Mesh (AH.side l) n (4*w))

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}

variable {Z : Type} [Fintype Z] {n' l' M A₀ A₁ L' h' : ℕ} {i : I}
    {E D₀ q p t U μ β ν η : ℝ} {D : Z → Bin n'}
    {S₀ P : Finset (AH.Coord n')} {V : Finset (Fin (AH.side n'))}
    {T : Record X (AH.side n')}
local notation "τ₆" => (β*scale t U)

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
local notation "B₉" => (r+pad m+1+1)
local notation "𝘍₁" => (Regime m w r A' ν p)
local notation "𝘍₂" => (budget 𝑑₄ w B₉)
local notation "𝘍₃" => (rimMax 𝑑₄ 𝘍₂ 𝘌₁)
local notation "𝘍₄" => (targetPrice p B₉)

variable {N : ℕ}
local notation "𝘍₆" => (Trio.Conditions δ t U μ β ν η 256 q' W' 300 𝘌₅ m')
local notation "𝘍₈" => (Trio.Offer i A' K q' W' 𝘍₂ 𝘍₃ 300 𝘌₅ 𝘍₄ η 256 ξ)

omit [Fintype X] [NeZero w] [AddCommGroup X] in
theorem Regime.prepare (z : 𝘍₁) (i : I) (N : ℕ) :
    ∀ᶠ K in atTop, ∃ q' W', Trio.Sizes A' K q' W' ∧ N ≤ q' ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ ξ : ℝ, 0 < ξ ∧
        Trio.Offer i A' K q' W' 𝘍₂ 𝘍₃ 300 𝘌₅ 𝘍₄ η 256 ξ := by
  obtain ⟨hr,hr',_⟩ := target_spec z.price B₉
  have hm : 0 < 𝘍₂ := Nat.succ_pos _
  filter_upwards [Trio.eventual_sizes z.active (max N 8),
    Trio.offer i A' 𝘍₃ 𝘌₅ hm (le_refl 300) (le_refl 256) hr hr'] with K h₁ h₂
  obtain ⟨u,v,hu,hv⟩ := h₁
  exact ⟨u,v,hu,(le_max_left ..).trans hv,h₂ u v hu ((le_max_right ..).trans hv)⟩

theorem obtain_samples [Fintype C] (h : 𝑮₅) (hg : Growth d 1)
    (hf : 𝘍₈) (ht : 0 < t) (hU : 0 < U) (hc : t/U < ξ) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem 𝑑₄ t U ν)
    (hs : Simple δ) (hd : 𝑑₄ ≤ 3) (hl : 1 ≤ τ₆/(AH.side m':ℝ))
    (hh : τ₆/(AH.side m':ℝ) ≤ 4/3) (A₀ : ℕ) :
    𝘍₆ ∧ ∀ᶠ N in atTop, ∀ u : X,
      Trio.Sampled δ (area (A.locate G u (4*w)) d B₉) t U μ β η 𝘍₄ i G A' K q' W' 𝘍₂ A₀ 𝘍₃ m' N := by
  have h₁ u := hf t U μ β ν ht hU hc hβ hn hv hμ δ
    (area (A.locate G u (4*w)) d B₉) A₀ m' l G hs (A.area_budget u G h hg) hd hl hh
  exact ⟨(h₁ (0:X)).1,eventually_all.mpr fun u => (h₁ u).2⟩

end Atlas

end AH.Mosaic
