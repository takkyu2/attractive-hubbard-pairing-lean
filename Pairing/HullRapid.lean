module

public import Pairing.HullSpan
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential decay in the common label space of the probes and source links -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "ℬ" => Clock.backbone (finePins I T)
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

theorem rapid_link (hg₀ : Geometry d) (hv₀ : ∀ x y, d x y ≤ length g x y)
    (hc : PrimaryChange A Λ W) (hh : Tiled (finePins I T) Λ A)
    (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hq : ∀ s, Clock.Piece.regular (Y^51) (pieces W A s))
    (hs : DirectTiles (δ := δ) d b k t U μ β T A) (hb : 1 ≤ b) (hy : b ≤ Y) :
    Rapid (island (ℬ + W) r₁ c₁) π₀ d b Y := by
  intro x y
  have hp := zero_lt_one.trans_le (hb.trans hy)
  by_cases hx : x ∈ Set.range c₁
  · by_cases hz : y ∈ Set.range r₁
    · obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hz
      rw [island,inlay_at hh.column_inj hh.row_inj]
      have he' := linked_inverse hc hh hd' hi ht hU hβ hn hv hμ hd hg hl (fun _ => hq)
        (direct_weight g hg₀ hv₀ hs hb hy (π₀ (r₁ j))) (recode Λ W A i) (recode Λ W A j)
      rw [recode_position,recode_origin,← recode_inv,hg₀.self,pow_zero,mul_one] at he'
      exact he'
    rw [island,inlay_col hz,abs_zero,zero_mul]
    positivity
  rw [island,inlay_row hx,abs_zero,zero_mul]
  positivity

end AH.Sweep.Beacon
