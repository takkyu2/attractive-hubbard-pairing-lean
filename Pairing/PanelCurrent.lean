module

public import Pairing.CutOnPanel
public import Pairing.CurrentLinks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! # Exponentially accurate winding readout from the physical tiles -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Beacon GibbsTrace Wick Records Wick.Clock Wick.Clock.ArrayCore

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

local notation "B₀" => basic P
local notation "R₀" => remainder Λ A
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A

variable {l : ℕ} (g : Spectral.Grid δ (side l)) (i : I)
local notation "Δ" => currentMatrix δ i (Prod.snd ∘ r₁) (Prod.snd ∘ c₁)
open Census Census.Group
local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I

variable [Fintype σ] {L h : ℕ} {ν : ℝ}

set_option maxHeartbeats 1200000 in
theorem scale_decay (hh : Tiled ℛ Λ A)
    (hd : 48*degree d₀ ≤ Y) (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (ho : Ordered P xs ys wt (calm Λ A) (Y^51) (localCeiling d₀ Y))
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (B₀ + s • R₀).det ≠ 0 ∧
    ∀ u v, |(B₀ + s • R₀)⁻¹ u v| * travel g u v ≤ 2 * Y^163 := by
  have hy : 2 ≤ Y := by linarith only [hd,degree_one d₀]
  have hy' : 1 ≤ Y := by linarith only [hy]
  have he : B₀+R₀ = Clock.interior P xs ys wt := hh.total.symm.trans (hh.listed (timed ..))
  have he' : B₀ + s • R₀ = Clock.interior P xs ys (s • wt) := insert_scaled he s
  rw [he']
  have hw := ho.scaled hs
  refine ⟨(ordered_log _ _ _ _ _ hw).1,?_⟩
  intro u v
  let b := Y^10
  have hb : 2 ≤ b := hy.trans ((pow_one Y).symm.le.trans (pow_le_pow_right₀ hy' (by decide)))
  have hb' : 1 ≤ b := by linarith only [hb]
  let f := separation g (r₁ v).2
  have hm := power_weight hh ho.pieces hl hb' (f := f) (space_lip g _) (r₁ v)
  have he' := hw.decay (hm.adapted hb') (power_margin hd) u v
  have hh' : radius I T L f (r₁ v) (r₁ v) = 0 :=
    by simp [radius,f,separation_self,elapsed_self]
  simp only [Function.comp_apply,hh',pow_zero,mul_one] at he'
  refine le_trans ?_ (he'.trans_eq (by unfold b; ring))
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [travel,separation_swap]
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb _).trans
    (pow_le_pow_right₀ hb' (le_max_left _ _))

def errorBound (l : ℕ) (b Q : ℝ) :=
  (b*(7*(side l:ℝ)) + (b*(7*(side l:ℝ)) * Q)*b)*Q

local notation "M₀" => spacetime δ t U μ β i T
include g

set_option maxHeartbeats 800000 in
theorem internal_current (hh : Tiled ℛ Λ A)
    (hd' : Simple δ) (hi : isolated δ T A) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν) (hd : 48*degree d₀ ≤ Y)
    (hg : GapScales (dt N*(β*U/2)) Y L h)
    (hl : ∀ s, (foot I T (A s)).card ≤ 4*L)
    (hq : 12/Y^99 ≤ 1 → ∀ z, Piece.regular (Y^51) (P z)) :
    |Flux.observe (pulled Λ A M₀) (pulled Λ A (tangent δ i M₀)) -
       signedMoves δ i A| * saving l ≤
      errorBound l (2 * Y^163) (charge I t β (spread I T A univ)) := by
  obtain ⟨ho,hc⟩ := residuals hh hd' hi ht hU hβ hn hv hμ hd hg hl hq
  have hs := scale_decay g hh hd hl ho
  change |Flux.observe (pulled Λ A M₀) (Δ (pulled Λ A M₀)) - _| * _ ≤ _
  rw [split_spacetime,hh.total,← net g i (0:X) Λ A hd']
  refine (Flux.current_error (basic_nz P ho.pieces) (fun s h => (hs s h).1)
    (baseline g i (0:X) hd' hh) _ (by unfold saving; positivity)
    (show 0 ≤ 7 * (side l:ℝ) from by positivity) (travel (A := A) (T := T)
      (t := t) (U := U) (μ := μ) (β := β) g)
    (fun u v => one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (fun s h => (hs s (Set.Ioo_subset_Icc_self h)).2) ?_).trans ?_
  · intro u
    exact ⟨_,_,baseline g i (c₁ u).2 hd' hh,response_link g i hd' hh ho.pieces u⟩
  · have hy := hg.wide
    have h₀ : 0 ≤ Flux.cost R₀ := sum_nonneg (fun _ _ => Flux.bill_nn _ _)
    have h₁ := h₀.trans hc
    unfold errorBound
    gcongr


end AH.Sweep.Panel
