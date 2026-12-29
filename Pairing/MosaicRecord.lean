module

public import Pairing.MosaicTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditional readings at all sites of an enlarged disk control all interior boxes -/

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
local notation "P₄" => pool I K ν
local notation "𝜋₄" => A.locate g o (4*w₄)
local notation "𝑅₄" => Record X (AH.side m)
local notation "𝑀₄" => Mesh L n (4*w₄)

open Sweep Wick.Clock
local notation "𝑆₄" => stock g T a₀ w₄
local notation "𝑊₄" => (occupancyCap I K ν)
variable {π : X → C}

def occupied (I : Type) [Fintype I] (a₀ : Fin (AH.side m)) (T : 𝑅₄) :=
  univ.filter fun x => onSpan (finePins I T) (pinSlot X I a₀) x

def sounded (I : Type) [Fintype I] (π : X → C) (d : C → C → ℕ) (r : ℕ)
    (b : Bin m) (a₀ : Fin (AH.side m)) (T : 𝑅₄) (c : C) :=
  ∀ x, d (π x) c ≤ r → copied b T x (present I T a₀ x)

def normal (g : Grid δ L) (π : X → C) (d : C → C → ℕ) (r : ℕ)
    (K ν : ℝ) [NeZero (cell K ν)] (a₀ : Fin (AH.side m)) (e : Bool)
    (T : 𝑅₄) (c : C) :=
  ∀ z, d (π z) c ≤ r → ¬Census.Face.abnormal g T a₀ e (4*(4*cell K ν)) (baseDensity I K ν) z

theorem read (h : 𝑀₄) (hd : Measure d') (hi : ∀ a b, d' a b ≤ d a b) {e : Bool}
    (hs : sounded I 𝜋₄ d' (r+1) b a₀ T c)
    (hp : c ∉ alarm g 𝜋₄ d' r K ν b a₀ e T) :
    normal g 𝜋₄ d' r K ν a₀ e T c := by
  intro z hz he
  refine hp (mem_filter.mpr ⟨mem_univ _,z,in_area.mpr hz,fun y hy => hs y ?_,he⟩)
  have ht := (hd.tri _ _ _).trans (Nat.add_le_add
    ((hd.symm ..).trans_le (A.oneBox g o h hi hy)) hz)
  rwa [Nat.add_comm] at ht

variable {g}

omit [Fintype C] [NeZero L] in
theorem normal.high (h : normal g π d r K ν a₀ true T c) (hz : d (π z) c ≤ r) :
    ((𝑆₄ z).card:ℝ) ≤ 𝑊₄ := le_of_not_ge (h z hz)

omit [Fintype C] [NeZero L] in
theorem normal.low (h : normal g π d r K ν a₀ false T c) (hz : d (π z) c ≤ r) :
    2*P₄ ≤ ((𝑆₄ z).card:ℝ) := by
  rw [pool_eq]
  exact le_of_not_ge (h z hz)

end Atlas

end AH.Mosaic
