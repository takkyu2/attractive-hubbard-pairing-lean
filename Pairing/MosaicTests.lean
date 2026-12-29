module

public import Pairing.MosaicCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical rare events for arbitrary translated boxes on the enlarged coarse grid -/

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
local notation "Z₀" => samples δ t U μ β i (AH.side m)
local notation "m₀" => ScaledMass δ t U μ β i (AH.side m)
local notation "𝜋₄" => A.locate g o (4*w₄)
local notation "𝑅₄" => Record X (AH.side m)
local notation "𝑀₄" => Mesh L n (4*w₄)

def alarm (g : Grid δ L) (π : X → C) (d : C → C → ℕ) (r : ℕ)
    (K ν : ℝ) [NeZero (cell K ν)] (b : Bin m) (a₀ : Fin (AH.side m))
    (e : Bool) (T : 𝑅₄) :=
  univ.filter (misread g (4*(4*cell K ν)) (baseDensity I K ν) b a₀ e (area π d r) T)

theorem rare (h : 𝑀₄) (hd' : Measure d') (hi : ∀ a b, d' a b ≤ d a b)
    (hg : Growth d' B) (hB : 0 < B)
    (hm : m₀) (hk : Small K ν) (hd : d₄ = 2 ∨ d₄ = 3)
    (hc : readings g w₄ t U μ β ρ₄ i (AH.side m))
    (he : AH.side m = j+j) (hb : 0 < b.len)
    (ht : Census.duration b.indices (β*scale t U) ≤ readDelay (d₄:ℝ) (ρ₄/10^20))
    (hp : 0 ≤ p) (hs : 16*reserve B r ≤ p^(r+1)*s₄)
    (a₀ : Fin (AH.side m)) (e : Bool) :
    Rare ((Z₀).law hm.positive) d' (alarm g 𝜋₄ d' r K ν b a₀ e) p :=
  hm.boxes hk hd hc (by have := h.large; omega) he hb ht
    (A.spread g o h hd' hi r) (A.choices g o h hg (by omega) r)
    hp (reserve_pos r hB).le hs a₀ e

end Atlas

end AH.Mosaic
