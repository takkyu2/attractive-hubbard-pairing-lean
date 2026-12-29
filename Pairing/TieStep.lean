module

public import Pairing.TieFloor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Logarithmic slopes of the binomial coefficients -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function

variable {I Y C E : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {l l' : I → C} {b : Y → C}

variable {n h m R k : ℕ} {j c u : ℤ} {ε δ b ζ : ℝ}

def slope (n : ℕ) (c : ℤ) := Real.log ((n:ℝ)-c) - Real.log ((c:ℝ)+1)

theorem adjacent (hc : 0 ≤ c) (hn : c < n) :
    Real.log (coeff n (c+1)) = Real.log (coeff n c) + slope n c := by
  have h : (c:ℝ) + 1 > 0 := by exact_mod_cast (show c+1 > 0 by omega)
  have h' : (n:ℝ) - c > 0 := sub_pos.mpr (by exact_mod_cast hn)
  have he : coeff n (c+1) * ((c:ℝ)+1) = coeff n c * ((n:ℝ)-c) := by
    rw [coeff,ite_eq_left (by omega),coeff,ite_eq_left hc,
      show (c+1).toNat = c.toNat+1 by omega]
    have h₀ := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n c.toNat)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega),
      show (c.toNat:ℝ) = (c:ℝ) by exact_mod_cast Int.toNat_of_nonneg hc] at h₀
    exact h₀
  have h₁ := (coeff_pos n c).mpr ⟨hc,hn.le⟩
  rw [← eq_div_iff h.ne'] at he
  rw [he,Real.log_div (mul_pos h₁ h').ne' h.ne',Real.log_mul h₁.ne' h'.ne',slope]
  ring

def centers (n m R : ℕ) : Finset ℤ := Icc (R + (m:ℤ)) ((n:ℤ)-R-m)

theorem center_span (hc : c ∈ centers n m R) (hu : |u| ≤ (m:ℤ)) :
    (R:ℤ) ≤ c+u ∧ c+u ≤ (n:ℤ) - R := by
  rw [centers,mem_Icc] at hc
  rw [abs_le] at hu
  omega

theorem log_cost {x y r : ℝ} (hr : 0 < r) (hx : r ≤ x) (hy : r ≤ y)
    (h : x - y ≤ ε*r) (hε : 0 ≤ ε) :
    Real.log x - Real.log y ≤ ε := by
  have h₁ := hr.trans_le hx
  have h₂ := hr.trans_le hy
  rw [← Real.log_div h₁.ne' h₂.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos h₁ h₂)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ h₂]
  linarith [h.trans (mul_le_mul_of_nonneg_left hy hε)]

theorem log_size {x y : ℝ} (hy : 0 < y) (hx : 0 < x) (h : x ≤ Real.exp b*y) :
    Real.log x - Real.log y ≤ b := by
  rw [← Real.log_div hx.ne' hy.ne',Real.log_le_iff_le_exp (div_pos hx hy)]
  exact (div_le_iff₀ hy).mpr h

end AH.Tie
