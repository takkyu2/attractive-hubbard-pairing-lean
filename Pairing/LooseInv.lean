module

public import Pairing.LooseArray
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Resolvent decay for all designated cuts without a length condition -/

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

local notation "Y" => dilate t U

variable {W : SqR (Point X I (side n))}

variable {d : Label m X → Label m X → ℕ} {B : Finset (Label m X)}
  {p : Bool → Label m X} {ν : ℝ} {D h : ℕ}
local notation "d₀" => Fintype.card I
open Census

variable {κ : Type} [Fintype κ] {f q : κ → Point X I (side n)}
  {s : ℝ}

open Wick.Clock
variable {j : κ → σ}
local notation "H₀" => raisedLinks Λ f q s
local notation "P" => pieces H₀ A
local notation "xs" => x Λ A
local notation "ys" => y Λ A
local notation "wt" => w Λ A
local notation "xt" => ((recode Λ H₀ A) ∘ xs)
local notation "yt" => ((recode Λ H₀ A) ∘ ys)

set_option maxHeartbeats 700000 in
theorem loose_decay (hg₀ : Geometry d) (hv₀ : ∀ x y, d x y ≤ length g x y)
    (gs : Vacancies A Λ j f q) (hh : Tiled (finePins I T) Λ A)
    (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hq : ∀ z ∉ Set.range j, Clock.Piece.regular (Y^51) (pieces Λ A z))
    (hL : 8*L+1 ≤ k) (ht₀ : (occupiedSteps T).card ≤ L) (hb : 1 ≤ b) (hy : b^4 ≤ Y)
    (hs : Steep d b s)
 (i z : Labels H₀ A) :
    |(pulled H₀ A (ℬ + H₀))⁻¹ i z| *
      (b^10)^d (π₀ (position H₀ A i)) (π₀ (origin H₀ A z)) ≤ 2 * Y^163 := by
  have hyd := dilate_spec ht hU
  obtain ⟨hr,_,hsmall,hc⟩ := small_parameters ht hU hyd hn hv hd
  rw [← hμ] at hc
  have hy' := zero_lt_one.trans_le hg.wide
  have hp : 0 ≤ localCeiling d₀ Y := by unfold localCeiling degree; positivity
  have h₀ : 0 ≤ dt (side n) := by unfold dt; positivity
  have h₁ := cost hh hd' hi ht hβ hr hc
  have ht' := timed δ t U μ β T
  have ho : Clock.Ordered P xt yt wt (calm Λ A) (Y^51) (localCeiling d₀ Y) := by
    refine recode_ordered hh ht' hr hp hsmall (gs.regular hh hs.1 hr hq) ?_
    intro s
    refine (sum_le_sum (fun i _ => h₁ i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (outputs hh s)) (by positivity)).trans
      (local_charge ht hβ hyd hg (hl s))
  rw [(gs.primary s).listed hh ht']
  have he := loose_array g hg₀ hv₀ hb hy hs gs hh hl hq hL ht₀ (π₀ (origin H₀ A z))
  have ht'' := ho.loose_decay he (fun _ => by positivity) (power_margin hd) i z
  rw [hg₀.self,pow_zero,mul_one] at ht''
  exact ht''.trans_eq (by ring)

end AH.Sweep.Beacon
