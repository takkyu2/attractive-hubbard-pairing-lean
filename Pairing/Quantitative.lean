module

public import Pairing.PanelScale
import Mathlib.Tactic.Positivity

/-! # An absolute log estimate on each selected submatrix of a prepared record -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Census Census.Group
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I

def faithful [Fintype σ] (δ : I → X) (t U μ β : ℝ) (T : Record X N)
    (A : σ → Placed (Depth N (width X I)) X) (a : I) (ε : ℝ) :=
  let W := lines δ t U μ β T
  let Q := pieces W A
  (pulled W A (spacetime δ t U μ β a T)).det ≠ 0 ∧
  |Real.log (pulled W A (spacetime δ t U μ β a T)).det -
    ∑ z, Real.log (Q z).volume -
      Wick.Clock.drift Q (x W A) (y W A) (w W A) (ArrayCore.calm W A)| ≤ ε

theorem quantitative [Fintype σ] {n K M L h : ℕ} {ν H : ℝ} {S : Finset (Coord n)}
    (hN : N = side n) (hh : Tiled ℛ Λ A) (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν)
    (hd : 48*degree d₀ ≤ Y) (hw : (spread I T A univ).card ≤ M*S.card) (hS : duration S (β*scale t U) ≤ H)
    (hg : GapScales (dt N*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hm : (univ.filter fun z => (P z).charged).card ≤ K)
    (hq : 12/Y^99 ≤ 1 → ∀ z, Piece.regular (Y^51) (P z)) (a : I) :
    faithful δ t U μ β T A a (accuracy d₀ K M H Y) := by
  subst N
  have hy := dilate_spec ht hU
  obtain ⟨hr,hu,hs,hc⟩ := small_parameters ht hU hy hn hv hd
  rw [← hμ] at hc
  have hy' := zero_lt_one.trans_le hg.wide
  have hp : 0 ≤ localCeiling d₀ Y := by unfold localCeiling degree; positivity
  obtain ⟨hz,hb⟩ := Panel.bound hh hd' hi ht hβ hr hc hp hs (hq hu)
    (fun z => local_charge ht hβ hy hg (hl z)) a
  refine ⟨hz,hb.trans ?_⟩
  rw [← combine_cost hg.wide]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hm) (by positivity)) hp)
    (mul_le_mul_of_nonneg_left (whole_charge (I := I) (S := S) (D := spread I T A univ) ht hβ hU hy hw hS) (by positivity))

end AH.Sweep.Panel
