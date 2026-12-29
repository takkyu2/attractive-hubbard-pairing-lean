module

public import Pairing.TieSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform logarithmic accuracy of the local packets -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function

variable {I Y C E : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {l l' : I → C} {b : Y → C}

variable {n h m R k : ℕ} {j c u : ℤ} {ε δ b ζ : ℝ}

structure Window (m R : ℕ) (δ : ℝ) : Prop where
  pos : 0 < R
  small : 2*(m:ℝ)^2 ≤ δ*R
  margin : 0 < δ

theorem Window.inner (_w : Window m R δ) (hc : c ∈ centers n m R) (hu : |u| ≤ (m:ℤ)) :
    0 < coeff n (c+u) := by
  have ht := center_span hc hu
  rw [coeff_pos]
  omega

theorem Window.at_center (w : Window m R δ) (hc : c ∈ centers n m R) : 0 < coeff n c := by
  simpa using w.inner hc (u := 0) (by simp)

theorem Window.tangent (w : Window m R δ) (hc : c ∈ centers n m R) (hu : |u| ≤ (m:ℤ)) :
    |Real.log (coeff n (c+u)) - (Real.log (coeff n c) + (u:ℝ)*slope n c)| ≤ δ := by
  let f (z : ℤ) := Real.log (coeff n (c+z)) - (z:ℝ)*slope n c
  have hr : (0:ℝ) < R := by exact_mod_cast w.pos
  have he : (0:ℝ) ≤ m / (R:ℝ) := by positivity
  have hs (z : ℤ) (hz : |z| ≤ (m:ℤ)) : |f (z+1) - f z| ≤ 2*((m:ℝ)/R) := by
    have ht := center_span hc hz
    have hp := w.pos
    dsimp only [f]
    rw [← add_assoc,adjacent (by omega) (by omega),Int.cast_add,Int.cast_one]
    convert slope_diff w.pos hc hz he (div_mul_cancel₀ _ hr.ne').ge using 2
    ring
  have hl : (m:ℝ)*(2*((m:ℝ)/R)) ≤ δ := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hr]
    linarith [w.small]
  have hg := (telescope f (by positivity) hs le_rfl hu).trans hl
  simp only [f,add_zero,Int.cast_zero,zero_mul,sub_zero] at hg
  convert hg using 2
  ring

end AH.Tie
