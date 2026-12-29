module

public import Pairing.TieBell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A nonnegative defect at every edge, small on the interior -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function

variable {I Y C E : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {l l' : I → C} {b : Y → C}

variable {n h m R k : ℕ} {j c u : ℤ} {ε δ b ζ : ℝ}

def slice (n h m R : ℕ) (δ ζ : ℝ) (j u : ℤ) :=
  if j-u ∈ centers n m R then packet n h δ ζ (j-u) u else 0

def rest (n h m R : ℕ) (δ ζ : ℝ) (j : ℤ) :=
  coeff n j - ∑ u ∈ core h, slice n h m R δ ζ j u

theorem rest_add (n h m R : ℕ) (δ ζ : ℝ) (j : ℤ) :
    rest n h m R δ ζ j + ∑ u ∈ core h, slice n h m R δ ζ j u = coeff n j :=
  sub_add_cancel ..

theorem slice_nn (n h m R : ℕ) (δ ζ : ℝ) (j u : ℤ) : 0 ≤ slice n h m R δ ζ j u := by
  unfold slice
  split
  · exact (packet_pos ..).le
  rfl

theorem Window.reserve (w : Window m R δ) (hl : h ≤ m) (n : ℕ) (j : ℤ) :
    (1 - Real.exp (-δ))*coeff n j ≤ rest n h m R δ ζ j := by
  have he : ∑ u ∈ core h, slice n h m R δ ζ j u ≤ Real.exp (-δ)*coeff n j := by
    conv_rhs => rw [← mul_one (Real.exp _ * _),← bell_sum h ζ,mul_sum]
    apply sum_le_sum
    intro u hu
    unfold slice
    split
    next hc =>
      have h₀ := w.packet_le (h := h) (ζ := ζ) hc
        ((core_iff.mp hu).trans (Int.ofNat_le.mpr hl))
      rwa [sub_add_cancel] at h₀
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (coeff_nn ..)) (bell_pos ..).le
  unfold rest
  linarith

theorem Window.rest_nn (w : Window m R δ) (hl : h ≤ m) (n : ℕ) (j : ℤ) :
    0 ≤ rest n h m R δ ζ j :=
  (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr w.margin.le)))
    (coeff_nn ..)).trans (w.reserve hl n j)

theorem Window.rest_pos (w : Window m R δ) (hl : h ≤ m) (hj : 0 < coeff n j) :
    0 < rest n h m R δ ζ j :=
  (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr w.margin))) hj).trans_le
    (w.reserve hl n j)

theorem Window.interior (w : Window m R δ) (hl : h ≤ m) (hj : j ∈ centers n (m+h) R) :
    rest n h m R δ ζ j ≤ 3*δ*coeff n j := by
  have he : Real.exp (-3*δ)*coeff n j ≤ ∑ u ∈ core h, slice n h m R δ ζ j u := by
    conv_lhs => rw [← mul_one (Real.exp _ * _),← bell_sum h ζ,mul_sum]
    apply sum_le_sum
    intro u hu
    have hc : j-u ∈ centers n m R := by
      rw [core_iff,abs_le] at hu
      rw [centers,mem_Icc] at hj ⊢
      omega
    rw [slice,ite_eq_left hc]
    have h₀ := w.packet_ge (h := h) (ζ := ζ) hc ((core_iff.mp hu).trans (Int.ofNat_le.mpr hl))
    rwa [sub_add_cancel] at h₀
  have h₀ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-3*δ)) (coeff_nn n j)
  unfold rest
  linarith

end AH.Tie
