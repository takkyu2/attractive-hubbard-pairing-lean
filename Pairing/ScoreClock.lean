module

public import Pairing.ScoreBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Bounding the electronic time intensity and the cost of a bad layer -/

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

variable {X : Type} [Fintype X]
local notation "v₉" => (Fintype.card X:ℝ)

def capIntensity (b : ℝ) := b^101 * b^100 * 2

theorem intensity_cap (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hc : β*scale t U/(side m:ℝ) ≤ Y) (hx : v₉ ≤ V) :
    intensity X U β m ≤ capIntensity Y * V := by
  have hm : 0 < (side m:ℝ) := by unfold side; positivity
  have hy : 0 < Y := Real.exp_pos _
  have hv := zero_le_one.trans (cubic_one l)
  calc
    _ = a₀ * Y^100 * 2 * v₉ := by
      rw [intensity,dilate_spec ht hU,Fintype.card_prod,Fintype.card_bool]
      push_cast
      field_simp
    _ ≤ _ := by
      have ha := exchange_cost ht hU hβ hc
      unfold capIntensity
      gcongr

def gapBudget (A : ℕ) (p : ℝ) := (A:ℝ) * 4 * (4*p+2*p^2)

theorem gap_budget_small (he : 0 < ε) (A : ℕ) (p : ℝ) :
    ∀ᶠ l in atTop, gapBudget A p ≤ ε*cubic l := by
  obtain ⟨n,hn⟩ := exists_nat_gt (gapBudget A p / ε)
  filter_upwards [eventually_ge_atTop n] with l hl
  have hs : ((n:ℝ)) ≤ (side l:ℝ) := by exact_mod_cast hl.trans (Nat.le_add_right l 4)
  have hv : 1 ≤ (side l:ℝ) := by unfold side; push_cast; linarith
  rw [mul_comm,← div_le_iff₀ he]
  exact (hn.le.trans hs).trans (le_self_pow₀ hv (by decide : 3 ≠ 0))

theorem gap_estimate {x p z : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hz : 0 < z)
    (hc : x ≤ p*V) (hb : gapBudget A p ≤ ε*V) (hw : w ≤ A) :
    w * (2*z*(4*x + 2*x^2) / D₉) ≤ ε*(z/2) := by
  have hv := cubic_one l
  have hv' := zero_lt_one.trans_le hv
  have hm : p*V ≤ p*V^2 := by
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hv (by decide : 2 ≠ 0)) hp
  have he : 4*x + 2*x^2 ≤ 4*(p*V^2)+2*(p*V)^2 := by
    have h := hc.trans hm
    gcongr
  calc
    _ ≤ A * (2*z*(4*(p*V^2)+2*(p*V)^2) / (V^3)) := by
      unfold clockWidth
      gcongr
    _ = gapBudget A p / V * (z/2) := by
      unfold gapBudget
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hv').mpr hb) (by positivity)

end AH.Sweep.Beacon
