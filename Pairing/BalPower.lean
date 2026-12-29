module

public import Pairing.DuetJoint
public import Pairing.LooseForce
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Common operating bounds for a bounded number of perimeter labels -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {a b Y : ℝ} {j : ℕ}

theorem enough_room (hy : 1024 ≤ Y) (ha : 0 ≤ a) (ha' : a ≤ 1/Y^1300) :
    4*(a*(Y^411*393216)) ≤ 1/Y^800 ∧ 2*(a*Y^411*393216^2) ≤ 1 ∧
      4*(a*Y^413) ≤ 1/Y^800 := by
  have hp : 1 ≤ Y := by linarith
  have h₁ : 1/Y^800 ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hp) |>.trans_eq (by norm_num)
  have h₂ : 4*(a*Y^411)*393216^2 ≤ 1/Y^800 := by
    have hc : (4:ℝ)*393216^2 ≤ Y^89 := by
      refine le_trans ?_ (pow_le_pow_right₀ hp (by decide : 4 ≤ 89))
      exact le_trans (by norm_num : (4:ℝ)*393216^2 ≤ 1024^4)
        (pow_le_pow_left₀ (by norm_num) hy _)
    calc
      _ ≤ 4*((1/Y^1300)*Y^411)*393216^2 := by gcongr
      _ = 4*393216^2/Y^889 := by field_simp
      _ ≤ Y^89/Y^889 := div_le_div_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp
  refine ⟨le_trans ?_ h₂,le_trans ?_ (h₂.trans h₁),?_⟩
  · linarith only [show 0 ≤ a*Y^411 by positivity]
  · linarith only [show 0 ≤ a*Y^411 by positivity]
  calc
    _ ≤ 4*((1/Y^1300)*Y^413) := by gcongr
    _ = 4/Y^887 := by field_simp
    _ ≤ Y^87/Y^887 := div_le_div_of_nonneg_right
      ((by linarith : 4 ≤ Y).trans (le_self_pow₀ hp (by decide))) (by positivity)
    _ = _ := by field_simp

theorem two_room (hy : 1024 ≤ Y) (ha : 0 ≤ a) (ha' : a ≤ 1/Y^1300)
    (hb : 1 ≤ b) (j : ℕ) :
    2*(a*Y^413) ≤ 1 ∧ 8*a*a*(Y^413/b^j)*(Y^413/b^j) ≤ 1 ∧
    16*a*a*(Y^413/b^j)*(Y^413/b^j) ≤ 1/Y^800/b^j := by
  have hp : 1 ≤ Y := by linarith
  have h₁ : 1/Y^800 ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n := 800) hp)
  have h₂ := (enough_room hy ha ha').2.2
  have h₃ : 4*(a*Y^413)/b^j ≤ 1/Y^800/b^j := by gcongr
  have h₄ := div_le_self (by positivity : 0 ≤ 1/Y^800) (one_le_pow₀ (n := j) hb)
  have hh : 16*a*a*(Y^413/b^j)*(Y^413/b^j) ≤ 1/Y^800/b^j := by
    convert (mul_le_of_le_one_right (by positivity : 0 ≤ 4*(a*Y^413)/b^j) (h₃.trans (h₄.trans h₁))).trans h₃ using 1
    ring
  refine ⟨?_,?_,hh⟩
  · linarith only [h₂.trans h₁]
  linarith only [hh.trans (h₄.trans h₁)]

end AH.Sweep.Beacon
