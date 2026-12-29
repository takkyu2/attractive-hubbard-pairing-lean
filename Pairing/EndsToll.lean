module

public import Pairing.EndsActive
public import Pairing.EndsCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interior log cost with a selected subfamily of all imposed links -/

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

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

local notation "r₁" => origin Λ A
local notation "Y" => dilate t U

variable {W : SqR (Point X I (side n))}

variable {d : Label m X → Label m X → ℕ} {B : Finset (Label m X)}
  {p : Bool → Label m X} {ν : ℝ} {D h : ℕ}
local notation "d₀" => Fintype.card I
open Census

open Wick.Clock
variable {C D' : Ends (Point X I (side n))} {s : ℝ}
local notation "F₀" => Ends.put C M₀ s
local notation "C₀" => Ends.sub C r₁

variable {K M : ℕ} {H : ℝ} {R : Finset (Coord n)}
local notation "E₀" => innerError d₀ K M H Y (dt (side n) * (β*U/2))

set_option maxHeartbeats 800000 in
theorem interior_toll {j : (C₀).idx → σ} (hj : Function.Injective C.row)
    (gs : Vacancies A Λ j (C₀).row (C₀).col) (hh : Tiled (finePins I T) Λ A)
    (hsim : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hu : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hgap : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : ∀ z, (foot I T (A z)).card ≤ 4*L)
    (gq : ∀ z ∉ Set.range j, Piece.regular (Y^51) (pieces Λ A z))
    (hs : 1 ≤ s) (hw : (spread I T A univ).card ≤ M*R.card)
    (hS : duration R (β*scale t U) ≤ H)
    (hK : (univ.filter fun z => (pieces Λ A z).charged).card ≤ K) :
    |Real.log (pulled Λ A F₀).det - (C₀).count * Real.log s -
       quoteCost δ t U μ β T A j| ≤ E₀ := by
  unfold pulled
  rw [Ends.sub_pull hj]
  exact loose_bill gs hh hsim hi ht hu hβ hn hv hμ hd hgap hl gq hs hw hS hK

end AH.Sweep.Beacon
