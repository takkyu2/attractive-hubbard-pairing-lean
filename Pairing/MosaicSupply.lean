module

public import Pairing.MosaicFill
public import Pairing.FixedMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two distinct time faces and one remaining short-arrival test suffice for thinning -/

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
local notation "s₄" => (cell K ν:ℝ)
local notation "w₄" => (4*(4*cell K ν):ℕ)
local notation "d₄" => Fintype.card I
local notation "ρ₄" => baseDensity I K ν
local notation "P₄" => pool I K ν
local notation "Z₀" => samples δ t U μ β i (AH.side m)
local notation "m₀" => ScaledMass δ t U μ β i (AH.side m)
local notation "𝜋₄" => A.locate g o (4*w₄)
local notation "𝑣₄" => A.vertex g o (4*w₄)
local notation "𝑀₄" => Mesh L n (4*w₄)

open Sweep Wick.Clock
variable {π : X → C}

variable {a₁ : Fin (AH.side m)} {b₁ : Bin m}
    {f : Record X (AH.side m) → X → X} {P : Record X (AH.side m) → X → Prop}
local notation "𝑋₄" => occupied I a₀
local notation "𝑈₄" => origins I 𝜋₄ d' r a₀ f P
local notation "𝑌₄" => alarm g 𝜋₄ d' (r+1) K ν b a₀ true
local notation "𝑌₅" => alarm g 𝜋₄ d' (r+1) K ν b₁ a₁ false

variable {ρ : C → C → ℕ}
local notation "𝑌₆" => missed g 𝜋₄ 𝑣₄ d' r K ν b b₁ a₀ a₁ f P
local notation "𝑃₆" => (tighten (tighten p))

theorem twoFaces (h : 𝑀₄) (hd' : Measure d') (hi : ∀ a b, d' a b ≤ d a b)
    (hg : Growth d' B) (hB : 0 < B) (hr : ∀ a b, ρ a b ≤ d' a b)
    (hm : m₀) (hk : Small K ν) (hd : d₄ = 2 ∨ d₄ = 3)
    (hc : readings g w₄ t U μ β ρ₄ i (AH.side m))
    (he : AH.side m = j+j) (hb : 0 < b.len) (hb₁ : 0 < b₁.len)
    (ht : Census.duration b.indices (β*scale t U) ≤ readDelay (d₄:ℝ) (ρ₄/10^20))
    (ht₁ : Census.duration b₁.indices (β*scale t U) ≤ readDelay (d₄:ℝ) (ρ₄/10^20))
    (hp : 0 ≤ p) (hs : 16*reserve B (r+1) ≤ 𝑃₆^(r+1+1)*s₄)
    (hv : Rare ((Z₀).law hm.positive) ρ (fun T => univ.filter (𝑌₆ T)) (tighten p)) :
    Populated d' r 𝜋₄ 𝑋₄ 𝑈₄ (fun T => (𝑌₄ T ∪ 𝑌₅ T) ∪ univ.filter (𝑌₆ T)) P₄ (allowance B r) ∧ Rare ((Z₀).law hm.positive) ρ (fun T => (𝑌₄ T ∪ 𝑌₅ T) ∪ univ.filter (𝑌₆ T)) p := by
  have hM : 0 ≤ P₄ := le_trans
    (zero_le_one.trans (one_le_logCell hk.hk hk.pos hk.one)) (pool_lower hk hd)
  refine ⟨A.fill g o h hd' hi hg (by omega) hM,?_⟩
  have hl := A.rare g o h hd' hi hg hB hm hk hd hc he hb ht (show 0 ≤ 𝑃₆ from sq_nonneg _) hs a₀ true
  have hh := A.rare g o h hd' hi hg hB hm hk hd hc he hb₁ ht₁ (show 0 ≤ 𝑃₆ from sq_nonneg _) hs a₁ false
  exact ((hl.union hh (sq_nonneg _)).reduce hr).union hv hp

end Atlas

end AH.Mosaic
