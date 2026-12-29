module

public import Pairing.BankBoost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Reserve for closing the boundary recurrence and for long reads -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wick Wick.Patch GibbsTrace Wire Spectral Records Panel

variable {Y b x z : ℝ} {l m n s : ℕ}

variable {t β A B C H E F : ℝ}

local notation "a₀" => (1/Y^1500)
local notation "A₀" => bankPrice a₀ (defectLimit t β m) 393216

theorem bank_charge (hy : 1024 ≤ Y) (hl : 0 ≤ β*t/(side m:ℝ)) (hc : β*t/(side m:ℝ) ≤ Y^101) :
    0 ≤ A₀ ∧ A₀ ≤ 1/Y^1300 := by
  have hp : 1 ≤ Y := by linarith
  have hm := (boost_hi hy hl hc).1
  have hn : 0 ≤ defectLimit t β m := by unfold defectLimit; positivity
  unfold bankPrice
  refine ⟨by positivity,?_⟩
  have hw : 2 + defectLimit t β m * 393216 ≤ Y^200 := by
    have hx := pow_le_pow_right₀ hp (by decide : 104 ≤ 200)
    have hz : (400000:ℝ) ≤ Y^2 := by nlinarith
    have hu := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ Y^102)
    linarith only [hx,hu,hm,one_le_pow₀ (n := 102) hp]
  calc
    _ = (2 + defectLimit t β m * 393216)/Y^1500 := by ring
    _ ≤ Y^200 / Y^1500 := div_le_div_of_nonneg_right hw (by positivity)
    _ = _ := by field_simp

theorem bank_reserve (hy : 1024 ≤ Y) (_ha : 0 ≤ A) (hu : A ≤ 1/Y^1300)
    (hx : 0 ≤ x) (hx' : x ≤ Y^410) (hz : 0 ≤ z) (hz' : z ≤ Y^410)
    (hc : 0 ≤ C) (hc' : C ≤ Y^2) :
    A*(x*C*z*C) ≤ 1/1024 := by
  have hp : 1 ≤ Y := by linarith
  calc
    _ ≤ (1/Y^1300)*(Y^410*Y^2*Y^410*Y^2) := by gcongr
    _ = 1/Y^476 := by field_simp
    _ ≤ 1/1024 := one_div_le_one_div_of_le (by norm_num) (hy.trans (le_self_pow₀ hp (by decide)))

end AH.Sweep.Beacon
