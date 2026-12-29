module

public import Pairing.ScoreSmall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Uniform envelope for the moving panel and its access charge -/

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
local notation "a₀" => (β*t/(side m:ℝ))
local notation "h₀" => (8*boosted t β Y m*Y)
local notation "h₁" => entryCap Y
local notation "a₁" => accessCap l Y
local notation "p₁" => panelCap l r N H Y
local notation "v₁" => visitPrice l a₁ h₁

variable {X : Type} [Fintype X]
local notation "v₉" => (Fintype.card X:ℝ)
local notation "K₉" => (Fintype.card X*r + Fintype.card X*N)
local notation "P₉" => panelPrice d K₉ (Fintype.card X) H  Y
local notation "a₉" => accessCost X a₀ h₀ D₉
local notation "v₈" => visitPrice l a₉ h₀
local notation "c₁" => (leak Y 300 * (2+7*Y^101) * 131072)
local notation "c₉" => allowance t β Y m 300

theorem panel_envelope (hh : 0 ≤ H) (hd : d ≤ 3) (hx : v₉ ≤ V) :
    0 ≤ P₉ ∧ P₉ ≤ p₁ := by
  have hg := (show 0 ≤ degree d from zero_le_one.trans (degree_one d))
  have hy : 0 < Y := Real.exp_pos _
  unfold panelPrice panelCap
  push_cast
  have hv := zero_le_one.trans (cubic_one l)
  have hg' : degree d ≤ degree 3 := by unfold degree; gcongr
  constructor
  · positivity
  gcongr

theorem entry_envelope (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hc : β*scale t U/(side m:ℝ) ≤ Y) :
    (0 ≤ h₀ ∧ h₀ ≤ h₁) ∧ (0 ≤ c₉ ∧ c₉ ≤ c₁) := by
  have hm : 0 < (side m:ℝ) := by unfold side; positivity
  have hy : 0 < Y := Real.exp_pos _
  have ha := exchange_cost ht hU hβ hc
  have hl : 0 ≤ leak Y 300 := by unfold leak; positivity
  constructor
  · unfold boosted expense entryCap
    exact ⟨by positivity, by gcongr⟩
  · unfold allowance defectLimit
    exact ⟨by positivity, by gcongr⟩

theorem visit_envelope (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hc : β*scale t U/(side m:ℝ) ≤ Y) (hx : v₉ ≤ V) :
    0 ≤ v₈ ∧ v₈ ≤ v₁ := by
  have hm : 0 < (side m:ℝ) := by unfold side; positivity
  have hy : 0 < Y := Real.exp_pos _
  have ha := exchange_cost ht hU hβ hc
  have hv := zero_le_one.trans (cubic_one l)
  have hd := zero_le_one.trans (clockWidth_one l)
  obtain ⟨hh,hg⟩ := (entry_envelope ht hU hβ hc).1
  have hh' := hh.trans hg
  have hz : 0 ≤ a₉ := by unfold accessCost; positivity
  have he : a₉ ≤ a₁ := by unfold accessCost accessCap; gcongr
  have hz' := hz.trans he
  unfold visitPrice
  exact ⟨by positivity, by gcongr⟩

end AH.Sweep.Beacon
