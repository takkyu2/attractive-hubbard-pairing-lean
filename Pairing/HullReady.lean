module

public import Pairing.HullGallery
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interior regularity and decay from the local tile inequalities -/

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

open Clock

theorem interior_ready (hg₀ : Geometry d) (hv₀ : ∀ x y, d x y ≤ length g x y)
    (hc : PrimaryChange A Λ W) (hh : Tiled (finePins I T) Λ A)
    (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hq : ∀ s, Clock.Piece.regular (Y^51) (pieces W A s))
    (hs : DirectTiles (δ := δ) d b k t U μ β T A) (hb : 1 ≤ b) (hy : b ≤ Y) :
    (pulled Λ A (ℬ + W)).det ≠ 0 ∧ Rapid (island (ℬ + W) r₁ c₁) π₀ d b Y := by
  refine ⟨?_,rapid_link g hg₀ hv₀ hc hh hd' hi ht hU hβ hn hv hμ hd hg hl hq hs hb hy⟩
  have hy₀ := dilate_spec ht hU
  obtain ⟨hr,_,hs',hc'⟩ := small_parameters ht hU hy₀ hn hv hd
  rw [← hμ] at hc'
  have hy' := zero_lt_one.trans_le hg.wide
  have hp : 0 ≤ localCeiling d₀ Y := by unfold localCeiling degree; positivity
  obtain ⟨hz,_⟩ := linked_bound hc hh hd' hi ht hβ hr hc' hp hs' hq
    (fun z => local_charge ht hβ hy₀ hg (hl z))
  rw [recode_det _ W]
  exact hz

theorem ordinary_ready (hg₀ : Geometry d) (hv₀ : ∀ x y, d x y ≤ length g x y)
    (hh : Tiled (finePins I T) Λ A)
    (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hq : ∀ s, Clock.Piece.regular (Y^51) (pieces Λ A s))
    (hL : 8*L+1 ≤ k) (ht₀ : (occupiedSteps T).card ≤ L) (hb : 1 ≤ b) (hy : b^16 ≤ Y) :
    (pulled Λ A M₀).det ≠ 0 ∧ Rapid (island M₀ r₁ c₁) π₀ d b Y := by
  have hs : DirectTiles (δ := δ) d b k t U μ β T A := by
    intro s x y
    have he' := label_close (m := m) g hL ht₀ (near_tile (hh.valid s) (hq s) (hl s) x y)
    exact (pow_le_pow_right₀ hb ((hv₀ _ _).trans (he'.trans (by decide : 4 ≤ 16)))).trans hy
  have hc : PrimaryChange A Λ Λ := fun _ _ h => (h rfl).elim
  rw [split_spacetime]
  exact interior_ready g hg₀ hv₀ hc hh hd' hi ht hU hβ hn hv hμ hd hg hl hq hs hb
    ((le_self_pow₀ hb (by decide : 16 ≠ 0)).trans hy)

end AH.Sweep.Beacon
