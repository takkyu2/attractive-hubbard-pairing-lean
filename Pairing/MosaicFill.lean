module

public import Pairing.MosaicArrival
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a two-time loss bound to the exact hypotheses of independent thinning -/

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
local notation "d₄" => Fintype.card I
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
local notation "𝑈₄" => origins I 𝜋₄ d' r a₀ f P
local notation "𝑌₄" => alarm g 𝜋₄ d' (r+1) K ν b a₀ true
local notation "𝑌₅" => alarm g 𝜋₄ d' (r+1) K ν b₁ a₁ false

def missed (g : Grid δ L) (π : X → C) (v : C → X) (d : C → C → ℕ)
    (r : ℕ) (K ν : ℝ) [NeZero (cell K ν)] (b b₁ : Bin m)
    (a₀ a₁ : Fin (AH.side m)) (f : 𝑅₄ → X → X) (P : 𝑅₄ → X → Prop)
    (T : 𝑅₄) (c : C) :=
  ¬(sounded I π d (r+1+1) b a₀ T c ∧ sounded I π d (r+1+1) b₁ a₁ T c ∧
    (((stock g T a₁ (4*(4*cell K ν)) (v c) \
      (origins I π d r a₀ f P T c).image (f T)).card):ℝ) ≤ pool I K ν)

local notation "𝑌₆" => missed g 𝜋₄ 𝑣₄ d' r K ν b b₁ a₀ a₁ f P

theorem fill (h : 𝑀₄) (hd : Measure d') (hi : ∀ a b, d' a b ≤ d a b)
    (hg : Growth d' B) (hdim : d₄ ≤ 3) (hM : 0 ≤ P₄)
    :
    Populated d' r 𝜋₄ 𝑋₄ 𝑈₄
      (fun T => (𝑌₄ T ∪ 𝑌₅ T) ∪ univ.filter (𝑌₆ T)) P₄ (allowance B r) := by
  intro T c hc
  simp only [mem_union,mem_filter,mem_univ,true_and,not_or] at hc
  obtain ⟨hs,hs',he⟩ := not_not.mp hc.2
  exact ⟨origins_sub,A.floor g o h hd (A.read g o h hd hi hs' hc.1.2) he,
    A.ceiling g o h hd hi hg hdim hM (A.read g o h hd hi hs hc.1.1)⟩

end Atlas

end AH.Mosaic
