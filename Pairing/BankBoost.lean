module

public import Pairing.BankBound
public import Pairing.UnionScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Probe threshold compensating for the local inverse and the two contact masses -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wick Wick.Patch GibbsTrace Wire Spectral Records Panel

variable {Y b x z : ℝ} {l m n s : ℕ}

variable {t β A B C H E F : ℝ}

def boosted (t β Y : ℝ) (m : ℕ) := Y^160 * expense t β Y m
def crossing (t β : ℝ) (m : ℕ) := 7 * (β*t/(side m:ℝ))

local notation "D₀" => (4*Y^163)
local notation "E₀" => boosted t β Y m
local notation "B₀" => crossing t β m

theorem crossing_nn (ht : 0 < t) (hβ : 0 < β) : 0 ≤ B₀ := by
  unfold crossing
  positivity

theorem boost_lo (hy : 1024 ≤ Y) :
    1024 ≤ E₀ ∧ D₀*(B₀*B₀) ≤ E₀/2 := by
  have hp : 1 ≤ Y := by linarith
  have hh : 1024 ≤ Y^160 := hy.trans (le_self_pow₀ hp (by decide))
  have hs : 4*Y^163 ≤ Y^160 * Y^40 := by
    have h₁ : 4 ≤ Y^37 := (show 4 ≤ Y by linarith).trans (le_self_pow₀ hp (by decide))
    rw [← pow_add,show 160+40 = 37+163 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have hu := mul_le_mul_of_nonneg_right hs (sq_nonneg (β*t/(side m:ℝ)))
  have hv := mul_nonneg (by positivity : 0 ≤ Y^160 * Y^40) (sq_nonneg (β*t/(side m:ℝ)))
  unfold boosted expense crossing
  constructor <;> linarith only [hh,hu,hv]

theorem boost_hi (hy : 1024 ≤ Y) (hl : 0 ≤ β*t/(side m:ℝ)) (hc : β*t/(side m:ℝ) ≤ Y^101) :
    defectLimit t β m ≤ Y^102 ∧ B₀ ≤ Y^410 ∧ 8*E₀ + E₀ ≤ Y^410 := by
  have hp : 1 ≤ Y := by linarith
  have hu : 9 * Y^101 ≤ Y^102 := by
    rw [show 102 = 101+1 by decide,pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hv := pow_le_pow_right₀ hp (by decide : 102 ≤ 410)
  have hw := one_le_pow₀ (n := 101) hp
  refine ⟨by unfold defectLimit; linarith only [hu,hc,hw],
    by unfold crossing; linarith only [hu,hc,hw,hv],?_⟩
  have he : expense t β Y m ≤ 147*Y^242 := by
    have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hc 2)
      (by positivity : 0 ≤ 2*Y^40)
    unfold expense
    linarith only [hx,one_le_pow₀ (n := 242) hp]
  have hg : 9*147 ≤ Y^8 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hy 8)
    norm_num
  rw [show 410 = 8+(160+242) by decide,pow_add,pow_add]
  unfold boosted
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Y^160),
    mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ Y^160 * Y^242)]

end AH.Sweep.Beacon
