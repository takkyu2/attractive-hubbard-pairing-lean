module

public import Pairing.MosaicLong
public import Pairing.ThinFare
public import Pairing.TrioInside
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical charge for a travelling particle and its available arrival volume -/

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
local notation "τ₆" => (β*scale t U)
local notation "N₆" => AH.side n'

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}
local notation "V₆" => Fintype.card X

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒟₉" => F.bins
local notation "𝒮₉" => F.full.indices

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
local notation "w₉" => (4*(4*cell K₃ ν):ℕ)
local notation "𝘍₂" => (budget 𝑑₄ w B₉)
local notation "𝘍₃" => (rimMax 𝑑₄ 𝘍₂ 𝘌₁)

variable {N : ℕ}
local notation "𝘍₆" => (Trio.Conditions δ t U μ β ν η 256 q' W' 300 𝘌₅ m')
local notation "𝘍₇" => (F.Timing δ t U μ β ν η 𝘌₀ 𝘌₃ 8 256 j₁ j₂ K L' h' 300 m' k' 𝘌₅)

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')
local notation "𝘎₅" => (p₀*2*(2*V₆+1)+3)
local notation "𝘎₆" => (tighten (tighten p))
local notation "𝘎₇" => (Regime m w r A' ν 𝘎₆)
local notation "𝘎₈" => (Trio.Sampled δ (𝑎₅ B₉) t U μ β η (targetPrice 𝘎₆ B₉) i G A' K q' W' 𝘍₂ 𝘎₅ 𝘍₃ m' N₆)

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)
local notation "𝘒₃" => (Heat.ticks 𝒟₉ τ₆)
local notation "𝘒₄" => (∑ j, 𝘒₃ (𝘑₇ j))
local notation "𝘒₅" => (∑ j, 𝘒₃ (𝘑₈ j))
local notation "𝘒₆" => (Heat.bias (w:ℝ))
local notation "𝘒₇" => (Heat.price I 𝘒₄ 𝘒₆ * Heat.price I 𝘒₅ 𝘒₆)
local notation "𝘒₈" => (Census.duration 𝒮₉ τ₆)

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning
local notation "𝘔₀" => (Coupled K₃ ν v m)
local notation "𝘔₁" => (physicalFactor K₃)
local notation "𝘔₂" => (bandPrice K₃)
local notation "𝘔₃" => (scanFactor I 𝘔₂ 𝘔₁)
local notation "𝘔₄" => (seedRate I m w 𝘔₁)
local notation "𝘔₅" => (𝘔₃*Census.Group.Heat.Motion.fill I m/(w:ℝ)^2)
local notation "𝘔₆" => (perSeed I 𝘌₀ η 8 (dilate t U) ν 𝘒₈ (w:ℝ) 𝘔₄)

theorem core_size [Fintype C] (h : 𝑮₅) (hg : Growth d 1) (hd : 𝑑₄ ≤ 3) (c : C) :
    ((𝑎₅ 0 c).card:ℝ) ≤ 512*(w:ℝ)^𝑑₄ := by
  have he := A.area_le G o h hg 0 c
  have hr : (𝑎₅ 0 c).card ≤ (8*w)^𝑑₄ := by
    simpa only [Nat.mul_zero,zero_add,one_pow,one_mul,← Nat.mul_assoc] using he
  refine (Nat.cast_le.mpr hr).trans ?_
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  exact mul_le_mul_of_nonneg_right (le_trans (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 8) hd) (by norm_num)) (by positivity)

set_option maxHeartbeats 900000 in
theorem ticket [Fintype C] (z : 𝘎₇) (hc : 𝘍₇) (h₁ : 𝘎₈) (hd : 𝘍₆)
    (hm : 𝘔₀) (hw : w = w₉) : 𝘔₆*𝘒₇ ≤ 𝘔₅ := by
  subst w
  have hy : 1 ≤ dilate t U := (by norm_num : (1:ℝ) ≤ 1024).trans hd.lower.base
  have ht₀ : 0 < τ₆ := by
    have := hd.hop; have := hd.pair; have := hd.temp
    unfold scale; positivity
  have he := hc.band.length.trans z.time
  refine seed_cost hm.unit hm.factor
    (hm.toll hd.dim le_rfl h₁.prices.product hy he) ?_
  have hu : 16 ≤ 𝘔₂ := by unfold bandPrice; linarith only [sq_nonneg (K₃+1)]
  linarith only [𝕍.inside ha ht₀.le,he,mul_le_mul_of_nonneg_right hu (sq_nonneg (w₉:ℝ))]

end Atlas

end AH.Mosaic
