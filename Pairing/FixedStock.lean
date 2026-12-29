module

public import Pairing.FixedSlack
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Actual rare sets for both readings of the density in translated boxes -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Records Census.Group GibbsTrace Panel Veil QXY.Ray Filter Topology Function Spectral

variable {X I C : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {N n m w L j r : ℕ} {δ : I → X} {t U μ β ρ p a H : ℝ} {i : I}
    {d : C → C → ℕ} {S : Finset C}

open Swarm Census.Face
variable [NeZero w] {g : Grid δ L} {U₀ : C → Finset X}
    {b : Bin n} {a₀ : Fin (side n)} {V : Finset X}
local notation "Z₀" => samples δ t U μ β i (side n)
local notation "m₀" => ScaledMass δ t U μ β i (side n)

open Thinning Census.Group.Heat.Motion
variable {K ν E : ℝ}
local notation "s₄" => (cell K ν:ℝ)
local notation "w₄" => (4*(4*cell K ν):ℕ)
local notation "d₄" => Fintype.card I
local notation "ρ₄" => baseDensity I K ν
local notation "M₄" => (E*s₄^12)

variable [Fintype C] [NeZero (cell K ν)]

def misread (g : Grid δ L) (w : ℕ) [NeZero w] (ρ : ℝ) (b : Bin n) (a₀ : Fin (side n))
    (h : Bool) (U₀ : C → Finset X) (T : Record X (side n)) (c : C) :=
  ∃ z ∈ U₀ c, oddBox g w ρ b a₀ h T z

theorem ScaledMass.boxes (hm : m₀) (hk : Small K ν) (hd : d₄ = 2 ∨ d₄ = 3)
    (hc : readings g w₄ t U μ β ρ₄ i (side n)) (hw : 4*w₄ ≤ L)
    (he : side n = j+j) (hb : 0 < b.len)
    (ht : Census.duration b.indices (β*scale t U) ≤ readDelay (d₄:ℝ) (ρ₄/10^20))
    (hu : SpreadBoxes g w₄ d r U₀) (hh : ∀ c, ((U₀ c).card:ℝ) ≤ M₄)
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hs : 16*E ≤ p^(r+1)*s₄)
    (a₀ : Fin (side n)) (h : Bool) :
    Rare ((Z₀).law hm.positive) d (fun T =>
      univ.filter (misread g w₄ ρ₄ b a₀ h U₀ T)) p :=
  (hm.faces hc hw he hb ht hu hh a₀ h).rare (by positivity) hp (stock_price hk hd hE hs)

end AH.Sweep.Beacon
