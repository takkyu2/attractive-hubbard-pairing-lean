module

public import Pairing.LooseFee
public import Pairing.CutRatio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A normalized interior price independent of all auxiliary pairings -/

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

variable {K M : ℕ} {H : ℝ} {R : Finset (Coord n)}
local notation "E₀" => innerError d₀ K M H Y (dt (side n) * (β*U/2))

def quoteCost (δ : I → X) (t U μ β : ℝ) (T : Record X (side n))
    (A : σ → Placed (Depth (side n) (width X I)) X) (j : κ → σ) :=
  (∑ i ∈ univ.filter (fun z => z ∉ Set.range j),
    Real.log (pieces (lines δ t U μ β T) A i).volume) + mainCost δ t U μ β T A

set_option maxHeartbeats 800000 in
theorem loose_bill
    (gs : Vacancies A Λ j f q) (hh : Tiled (finePins I T) Λ A)
    (hsim : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hu : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hgap : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : ∀ z, (foot I T (A z)).card ≤ 4*L)
    (gq : ∀ z ∉ Set.range j, Piece.regular (Y^51) (pieces Λ A z))
    (hs : 1 ≤ s) (hw : (spread I T A univ).card ≤ M*R.card)
    (hS : duration R (β*scale t U) ≤ H)
    (hK : (univ.filter fun z => (pieces Λ A z).charged).card ≤ K) :
    |Real.log (pulled Λ A F₀).det - Fintype.card κ * Real.log s -
       quoteCost δ t U μ β T A j| ≤ E₀ := by
  have hreg := gs.regular hh hs (one_le_pow₀ hgap.wide) gq
  obtain ⟨_,he⟩ := linked_direct (gs.primary s) rfl hh hsim hi ht hu hβ hn hv hμ hd hw hS
    hgap hl hK hreg
  rw [gs.opened_log hh hs,← sub_add_eq_sub_sub,add_assoc ((Fintype.card κ : ℝ) * Real.log s),sub_add_eq_sub_sub] at he
  rw [split_spacetime,← links_add]
  unfold quoteCost innerError
  convert he using 1
  congr 7

end AH.Sweep.Beacon
