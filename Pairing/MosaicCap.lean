module

public import Pairing.MosaicFill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The same upper alarm also enforces the cap for every list measurement -/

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

open Records Census.Face Census.Group GibbsTrace Thinning
variable [Fintype C] {K ν p t U μ β : ℝ} [NeZero (cell K ν)]
    {i : I} {j : ℕ} {b : Bin m} {a₀ : Fin (AH.side m)} {T : Record X (AH.side m)}
local notation "w₄" => (4*(4*cell K ν):ℕ)
local notation "ρ₄" => baseDensity I K ν
local notation "𝜋₄" => A.locate g o (4*w₄)
local notation "𝑀₄" => Mesh L n (4*w₄)

open Sweep Wick.Clock
local notation "𝑊₄" => (occupancyCap I K ν)
variable {π : X → C}

variable {a₁ : Fin (AH.side m)} {b₁ : Bin m}
    {f : Record X (AH.side m) → X → X} {P : Record X (AH.side m) → X → Prop}

omit [Fintype C] [Fintype I] in
theorem intersects (h : 𝑀₄) (hd : Measure d') (hi : ∀ a b, d' a b ≤ d a b)
    {Y : Finset X} (hy : Y ⊆ area 𝜋₄ d' r c)
    (hz : ∃ x ∈ Y, Covers g w₄ z x) :
    d' (𝜋₄ z) c ≤ r+1 := by
  obtain ⟨x,hx,hzx⟩ := hz
  rw [Nat.add_comm r]
  exact (hd.tri ..).trans (Nat.add_le_add (A.oneBox g o h hi hzx) (in_area.mp (hy hx)))

variable {l : ℕ} (G : Grid δ (AH.side l))
local notation "𝑇₅" => A.locate G o (4*w₄)

omit [Fintype C] in
theorem lists (h : Mesh (AH.side l) n (4*w₄)) (hd : Measure d') (hi : ∀ a b, d' a b ≤ d a b)
    {Y : Finset X} (hy : Y ⊆ area 𝑇₅ d' r c)
    (hρ : 0 ≤ ρ₄) (hu : normal G 𝑇₅ d' (r+1) K ν a₀ true T c) :
    capped G Y a₀ w₄ 𝑊₄ T :=
  cap_of_stock T a₀ G hρ fun z hz => hu z (A.intersects G o h hd hi hy hz)

end Atlas

end AH.Mosaic
