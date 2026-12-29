module

public import Pairing.SourceLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering a cofactor from bounds at two positive strengths, without a sign rule -/

@[expose] public section
noncomputable section
open Classical Matrix
namespace AH.Wick.Clock
open GibbsTrace

theorem log_window {a b x : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    (h : |Real.log b - (Real.log a + x)| ≤ Real.log 2) :
    a * Real.exp x / 2 ≤ |b| ∧ |b| ≤ 2 * (a * Real.exp x) := by
  rw [abs_le] at h
  have h₀ := Real.exp_log (by norm_num : (0 : ℝ) < 2)
  have he := Real.exp_log (abs_pos.mpr hb)
  rw [Real.log_abs] at he
  constructor
  · have hh := Real.exp_le_exp.mpr
      (show Real.log a + x - Real.log 2 ≤ Real.log b from by linarith only [h])
    rw [Real.exp_sub,Real.exp_add,Real.exp_log ha,he,h₀] at hh
    exact hh
  have hh := Real.exp_le_exp.mpr
    (show Real.log b ≤ Real.log 2 + (Real.log a + x) from by linarith only [h])
  rw [Real.exp_add,Real.exp_add,Real.exp_log ha,he,h₀] at hh
  exact hh

theorem two_values {A B x : ℝ}
    (h : ∀ a : ℝ, 1/8 ≤ a → a ≤ 1 → A+a*B ≠ 0 ∧
      |Real.log (A+a*B) - (Real.log a + x)| ≤ Real.log 2) :
    Real.exp x / 4 ≤ |B| := by
  obtain ⟨h₁,h₁'⟩ := h 1 (by norm_num) le_rfl
  obtain ⟨h₂,h₂'⟩ := h (1/8) le_rfl (by norm_num)
  have h₃ := (log_window one_pos h₁ h₁').1
  have h₄ := (log_window (by norm_num) h₂ h₂').2
  have hh : |A+1*B| ≤ |A+1/8*B| + (7/8)*|B| := by
    rw [show A+1*B = (A+1/8*B) + (7/8)*B by ring]
    exact (abs_add_le ..).trans_eq (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7/8)])
  linarith only [h₃,h₄,hh,abs_nonneg B]

theorem source_lower {α : Type} [Fintype α] [DecidableEq α]
    (M : SqR α) (u v : α) (x : ℝ)
    (h : ∀ a : ℝ, 1/8 ≤ a → a ≤ 1 → (addLink M u v a).det ≠ 0 ∧
      |Real.log (addLink M u v a).det - (Real.log a + x)| ≤ Real.log 2) :
    Real.exp (2*x)/16 ≤ M.adjugate v u ^ 2 := by
  simp only [addLink_det] at h
  have hh := pow_le_pow_left₀ (by positivity) (two_values h) 2
  rw [div_pow,sq_abs,← Real.exp_nat_mul,Nat.cast_ofNat] at hh
  norm_num at hh
  exact hh

end AH.Wick.Clock
