module

public import Pairing.Dominant
public import Pairing.Reindexed
public import Pairing.PanelDecay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Explicit interior log estimate when adding sources to the directed tiles -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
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


open Census Census.Group GibbsTrace
local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I

set_option maxHeartbeats 600000 in
theorem linked_direct {W : SqR (Node X I N)} (hc' : PrimaryChange A Λ W) [Fintype σ] {n K M L h : ℕ} {ν H : ℝ} {S : Finset (Coord n)}
    (hN : N = side n) (hh : Tiled ℛ Λ A) (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν)
    (hd : 48*degree d₀ ≤ Y) (hw : (spread I T A univ).card ≤ M*S.card) (hS : duration S (β*scale t U) ≤ H)
    (hg : GapScales (dt N*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hm : (univ.filter fun z => (P z).charged).card ≤ K)
    (hq : ∀ z, Piece.regular (Y^51) (pieces W A z)) :
    (pulled Λ A (backbone ℛ + W)).det ≠ 0 ∧
    |Real.log (pulled Λ A (backbone ℛ + W)).det - ∑ z, Real.log (pieces W A z).volume -
      mainCost δ t U μ β T A| ≤ accuracy d₀ K M H Y + M * H * degree d₀ * (dt N * (β*U/2)) := by
  subst N
  have hy := dilate_spec ht hU
  obtain ⟨hr,_,hs,hc⟩ := small_parameters ht hU hy hn hv hd
  rw [← hμ] at hc
  have hy' := zero_lt_one.trans_le hg.wide
  have hp : 0 ≤ localCeiling d₀ Y := by unfold localCeiling degree; positivity
  obtain ⟨hz,hb⟩ := linked_bound hc' hh hd' hi ht hβ hr hc hp hs hq
    (fun z => local_charge ht hβ hy hg (hl z))
  rw [recode_det _ W]
  refine ⟨hz,(abs_sub_le _ _ _).trans
    (add_le_add (hb.trans ?_) ((contact_sum hh hd' ((le_mul_of_one_le_right (abs_nonneg _) hr).trans hc)).trans ?_))⟩
  · rw [← combine_cost hg.wide]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hm) (by positivity)) hp)
      (mul_le_mul_of_nonneg_left (whole_charge (I := I) (S := S) (D := spread I T A univ) ht hβ hU hy hw hS) (by positivity))
  apply (mul_le_mul_of_nonneg_right
    (whole_charge (I := I) (D := spread I T A univ) ht hβ hU hy hw hS)
    (by unfold dt; positivity : 0 ≤ dt (side n) * β * t)).trans
  rw [dilate_spec ht hU]
  exact le_of_eq (by field_simp)

end AH.Sweep.Panel
