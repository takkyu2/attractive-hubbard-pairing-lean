module

public import Pairing.HullReady
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The uniform internal estimate at every finite source strength -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "Y" => dilate t U

variable {W : SqR (Point X I (side n))}

variable {d : Label m X → Label m X → ℕ} {B : Finset (Label m X)}
  {p : Bool → Label m X} {ν : ℝ} {D h : ℕ}
local notation "d₀" => Fintype.card I
open Census

variable {κ : Type} [Fintype κ] {f q : κ → Point X I (side n)}
  {s : ℝ}
local notation "F₀" => Clock.raisedLinks M₀ f q s

theorem raised_ready {j : κ → σ} (hg₀ : Geometry d) (hv₀ : ∀ x y, d x y ≤ length g x y)
    (gs : Vacancies A Λ j f q) (hh : Tiled (finePins I T) Λ A)
    (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hq : ∀ z ∉ Set.range j, Clock.Piece.regular (Y^51) (pieces Λ A z))
    (hL : 8*L+1 ≤ k) (ht₀ : (occupiedSteps T).card ≤ L) (hb : 1 ≤ b) (hy : b^16 ≤ Y)
    (hD : ∀ z, d (π₀ (f z)) (π₀ (q z)) ≤ 8) (hs : 1 ≤ s) :
    (pulled Λ A F₀).det ≠ 0 ∧ Rapid (island F₀ r₁ c₁) π₀ d b Y := by
  have hv' := gs.regular hh hs (one_le_pow₀ (n := 51) hg.wide) hq
  have hs' := direct_from_endpoints g hg₀ hv₀ gs hL ht₀ hh hl hq hD hb hy
  rw [split_spacetime,← Clock.links_add]
  exact interior_ready g hg₀ hv₀ (gs.primary s) hh hd' hi ht hU hβ hn hv hμ hd hg hl hv' hs' hb
    ((le_self_pow₀ hb (by decide : 16 ≠ 0)).trans hy)

end AH.Sweep.Beacon
