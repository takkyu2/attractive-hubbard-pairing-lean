module

public import Pairing.MosaicCeiling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From short arrivals in a counting box to local supplies of occupied origins -/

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
local notation "𝑣₄" => A.vertex g o (4*w₄)
local notation "𝑅₄" => Record X (AH.side m)
local notation "𝑀₄" => Mesh L n (4*w₄)

open Sweep Wick.Clock
variable {π : X → C}

variable {a₁ : Fin (AH.side m)} {b₁ : Bin m}
    {f : Record X (AH.side m) → X → X} {P : Record X (AH.side m) → X → Prop}
local notation "𝑋₄" => occupied I a₀
local notation "𝑇₄" => stock g T a₁ w₄ (𝑣₄ c)

def origins (I : Type) [Fintype I] (π : X → C) (d : C → C → ℕ) (r : ℕ)
    (a₀ : Fin (AH.side m)) (f : 𝑅₄ → X → X) (P : 𝑅₄ → X → Prop)
    (T : 𝑅₄) (c : C) :=
  (occupied I a₀ T).filter fun x => d (π x) c ≤ r ∧ π (f T x) = c ∧ P T x

local notation "𝑉₄" => origins I π d r a₀ f P
local notation "𝑈₄" => origins I 𝜋₄ d' r a₀ f P

omit [Fintype C] in
theorem origins_local : Localized d r π 𝑉₄ :=
  fun _ _ _ h => (mem_filter.mp h).2.1

omit [Fintype C] in
theorem origins_sub : 𝑉₄ T c ⊆ 𝑋₄ T := filter_subset ..

omit [NeZero L] [Fintype C] in
theorem floor (h : 𝑀₄) (hd : Measure d')
    (hl : normal g 𝜋₄ d' (r+1) K ν a₁ false T c)
    (he : (((𝑇₄ \ (𝑈₄ T c).image (f T)).card):ℝ) ≤ P₄) :
    P₄ ≤ ((𝑈₄ T c).card:ℝ) := by
  have hz := A.inner g o h (center_covered g w₄ (𝑣₄ c))
  have hx := hl.low (z := 𝑣₄ c) (by rw [hz,hd.self]; omega)
  have ht : 𝑇₄ ⊆ (𝑇₄ \ (𝑈₄ T c).image (f T)) ∪ (𝑈₄ T c).image (f T) := by
    intro x hx
    by_cases ha : x ∈ (𝑈₄ T c).image (f T)
    · exact mem_union_right _ ha
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,ha⟩)
  have hu := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card ht).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_image_le ..) _)))
  rw [Nat.cast_add] at hu
  linarith only [hu,hx,he]

end Atlas

end AH.Mosaic
