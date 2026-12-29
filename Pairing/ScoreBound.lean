module

public import Pairing.ScoreCompare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Temperature-uniform control of the score for large physical sides -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Records GibbsTrace Panel Census.Group Filter Topology Spectral

open Wick
variable {m n l d r N A w : ℕ} {t U β H b ε : ℝ}
local notation "V" => cubic l
local notation "D₉" => clockWidth l
local notation "Y" => dilate t U
local notation "h₁" => entryCap Y
local notation "a₁" => accessCap l Y
local notation "p₁" => panelCap l r N H Y
local notation "v₁" => visitPrice l a₁ h₁
local notation "q₁" => scoreCap l r N A H Y

variable {X : Type} [Fintype X]
local notation "v₉" => (Fintype.card X:ℝ)
local notation "K₉" => (Fintype.card X*r + Fintype.card X*N)
local notation "P₉" => panelPrice d K₉ (Fintype.card X) H  Y
local notation "q₉" => recordedPrice X l m 300 t β Y D₉ P₉ w

set_option maxHeartbeats 950000 in
theorem recorded_envelope (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hc : β*scale t U/(side m:ℝ) ≤ Y) (hH : 0 ≤ H) (hd : d ≤ 3)
    (hx : v₉ ≤ V) (hw : w ≤ A * Fintype.card X) :
    q₉ ≤ q₁ := by
  obtain ⟨hv,hv'⟩ := visit_envelope ht hU hβ hc hx
  obtain ⟨hp,hp'⟩ := panel_envelope (r := r) (N := N) (t := t) (U := U) hH hd hx
  obtain ⟨ha,ha'⟩ := (entry_envelope ht hU hβ hc).2
  have hy : 0 < Y := Real.exp_pos _
  have hc' := zero_le_one.trans (cubic_one l)
  have hw' : (w:ℝ) ≤ A * V :=
    le_trans (by exact_mod_cast hw : (w:ℝ) ≤ A*v₉) (by gcongr)
  have hr : 0 ≤ internalRate l Y P₉ := by unfold internalRate Flux.Gauge.toll; positivity
  have hr' : internalRate l Y P₉ ≤ internalRate l Y p₁ := by
    unfold internalRate Flux.Gauge.toll
    gcongr
  have ha₁ := ha.trans ha'
  have hp₁ := hp.trans hp'
  have hv₁ := hv.trans hv'
  have hr₁ := hr.trans hr'
  unfold recordedPrice scoreCap
  refine add_le_add (triple_mono (by positivity) ?_) ?_
  · gcongr
  · unfold errorBound
    gcongr

theorem score_small (ht : 0 < t) (hU : 0 < U) (hH : 0 ≤ H) (he : 0 < ε) (r N A : ℕ) :
    ∀ᶠ l in atTop, ∀ (X : Type) [Fintype X] (β : ℝ) (m d w : ℕ),
      0 < β → β*scale t U/(side m:ℝ) ≤ Y → d ≤ 3 → (Fintype.card X:ℝ) ≤ cubic l →
      w ≤ A * Fintype.card X →
      recordedPrice X l m 300 t β Y (clockWidth l)
        (panelPrice d (Fintype.card X*r + Fintype.card X*N) (Fintype.card X) H Y) w /
          ((side l:ℝ)*saving l) ≤ ε/(side l:ℝ) := by
  have hy : 0 < Y := Real.exp_pos _
  filter_upwards [(moderate_score hH hy r N A).small he] with l hl X inst β m d w hβ hc hd hx hw
  have hv : 0 ≤ (side l:ℝ) := by positivity
  have hs : 0 ≤ saving l := by unfold saving; positivity
  rw [mul_comm (side l:ℝ),← div_div]
  exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right
    (recorded_envelope (r := r) (N := N) ht hU hβ hc hH hd hx hw) hs).trans hl) hv

end AH.Sweep.Beacon
