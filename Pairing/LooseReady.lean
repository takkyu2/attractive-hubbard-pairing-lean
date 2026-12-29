module

public import Pairing.LooseInv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both interior bounds at sufficiently large link strength -/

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

open Wick.Clock
variable {j : κ → σ}
local notation "H₀" => raisedLinks Λ f q s
local notation "P" => pieces H₀ A
local notation "xs" => x Λ A
local notation "ys" => y Λ A
local notation "xt" => ((recode Λ H₀ A) ∘ xs)
local notation "yt" => ((recode Λ H₀ A) ∘ ys)

set_option maxHeartbeats 820000 in
theorem loose_ready (hg₀ : Geometry d) (hv₀ : ∀ x y, d x y ≤ length g x y)
    (gs : Vacancies A Λ j f q) (hh : Tiled (finePins I T) Λ A)
    (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hq : ∀ z ∉ Set.range j, Clock.Piece.regular (Y^51) (pieces Λ A z))
    (hL : 8*L+1 ≤ k) (ht₀ : (occupiedSteps T).card ≤ L) (hb : 1 ≤ b) (hy : b^4 ≤ Y)
    (hs : Steep d b s) :
    (pulled Λ A F₀).det ≠ 0 ∧ Rapid (island F₀ r₁ c₁) π₀ d b Y := by
  rw [split_spacetime,← Clock.links_add]
  have hy' := zero_lt_one.trans_le hg.wide
  constructor
  · have hy₀ := dilate_spec ht hU
    obtain ⟨hr,_,hs',hc'⟩ := small_parameters ht hU hy₀ hn hv hd
    rw [← hμ] at hc'
    have hp : 0 ≤ localCeiling d₀ Y := by unfold localCeiling degree; positivity
    obtain ⟨hz,_⟩ := linked_bound (gs.primary s) hh hd' hi ht hβ hr hc' hp hs'
      (gs.regular hh hs.1 hr hq) (fun z => local_charge ht hβ hy₀ hg (hl z))
    rw [recode_det _ H₀]
    exact hz
  intro x y
  by_cases hx : x ∈ Set.range c₁
  · by_cases hz : y ∈ Set.range r₁
    · obtain ⟨i,rfl⟩ := hx
      obtain ⟨a,rfl⟩ := hz
      rw [island,inlay_at hh.column_inj hh.row_inj]
      have he' := loose_decay g hg₀ hv₀ gs hh hd' hi ht hU hβ hn hv hμ hd hg hl hq hL ht₀
        hb hy hs (recode Λ H₀ A i) (recode Λ H₀ A a)
      rw [recode_position,recode_origin,← recode_inv] at he'
      exact he'
    rw [island,inlay_col hz,abs_zero,zero_mul]
    positivity
  rw [island,inlay_row hx,abs_zero,zero_mul]
  positivity

end AH.Sweep.Beacon
