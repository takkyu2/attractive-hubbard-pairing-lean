module

public import Pairing.TieStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The tangent error on a fixed-width integer window -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function

variable {I Y C E : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {l l' : I → C} {b : Y → C}

variable {n h m R k : ℕ} {j c u : ℤ} {ε δ b ζ : ℝ}

theorem slope_size (hR : 0 < R) (hc : c ∈ centers n m R) (hn : (n:ℝ) ≤ Real.exp b * R) :
    |slope n c| ≤ b := by
  rw [centers,mem_Icc] at hc
  have h₀ : (0:ℝ) < R := by exact_mod_cast hR
  have h₁ : (R:ℝ) ≤ n - (c:ℝ) := by exact_mod_cast (show (R:ℤ) ≤ n-c by omega)
  have h₂ : (R:ℝ) ≤ c + (1:ℝ) := by exact_mod_cast (show (R:ℤ) ≤ c+1 by omega)
  have h₃ : (c:ℝ)+1 ≤ n := by exact_mod_cast (show c+1 ≤ (n:ℤ) by omega)
  have h₄ : (0:ℝ) ≤ c := by exact_mod_cast (show 0 ≤ c by omega)
  rw [slope,abs_sub_le_iff]
  exact ⟨log_size (h₀.trans_le h₂) (h₀.trans_le h₁)
    ((sub_le_self _ h₄).trans (hn.trans (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le))),
    log_size (h₀.trans_le h₁) (h₀.trans_le h₂)
    (h₃.trans (hn.trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)))⟩

theorem slope_diff (hR : 0 < R) (hc : c ∈ centers n m R) (hu : |u| ≤ (m:ℤ))
    (hε : 0 ≤ ε) (hm : (m:ℝ) ≤ ε*R) :
    |slope n (c+u) - slope n c| ≤ 2*ε := by
  have ht := center_span hc hu
  rw [centers,mem_Icc] at hc
  have h₀ : (0:ℝ) < R := by exact_mod_cast hR
  have h₁ : (R:ℝ) ≤ n - (c:ℝ) := by exact_mod_cast (show (R:ℤ) ≤ n-c by omega)
  have h₂ : (R:ℝ) ≤ c + (1:ℝ) := by exact_mod_cast (show (R:ℤ) ≤ c+1 by omega)
  have h₃ : (R:ℝ) ≤ n - ((c:ℝ)+u) := by exact_mod_cast (show (R:ℤ) ≤ n-(c+u) by omega)
  have h₄ : (R:ℝ) ≤ c + (u:ℝ) + 1 := by exact_mod_cast (show (R:ℤ) ≤ c+u+1 by omega)
  have h₅ : |(u:ℝ)| ≤ m := by exact_mod_cast hu
  rw [abs_le] at h₅
  rw [slope,slope,Int.cast_add,abs_sub_le_iff]
  constructor
  · linarith [log_cost h₀ h₃ h₁ (by linarith : _ ≤ ε*R) hε,
      log_cost h₀ h₂ h₄ (by linarith : _ ≤ ε*R) hε]
  · linarith [log_cost h₀ h₁ h₃ (by linarith : _ ≤ ε*R) hε,
      log_cost h₀ h₄ h₂ (by linarith : _ ≤ ε*R) hε]

theorem telescope (f : ℤ → ℝ) (hε : 0 ≤ ε) (hstep : ∀ z : ℤ, |z| ≤ (m:ℤ) →
    |f (z+1) - f z| ≤ ε) (hk : k ≤ m) (hu : |u| ≤ (k:ℤ)) :
    |f u - f 0| ≤ (k:ℝ)*ε := by
  induction k generalizing u with
  | zero =>
    rw [abs_le] at hu
    simp [show u = 0 by omega]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    by_cases h₀ : u = 0
    · simpa [h₀] using (add_nonneg hε (mul_nonneg (Nat.cast_nonneg k) hε))
    by_cases h : 0 < u
    · rw [abs_le] at hu
      have hv : |u-1| ≤ (k:ℤ) := by rw [abs_le]; omega
      have ht := hstep (u-1) (hv.trans (by omega))
      rw [sub_add_cancel] at ht
      exact (abs_sub_le _ _ _).trans (add_le_add ht (ih (by omega) hv))
    rw [abs_le] at hu
    have hv : |u+1| ≤ (k:ℤ) := by rw [abs_le]; omega
    have ht := hstep u (by rw [abs_le]; omega)
    rw [abs_sub_comm] at ht
    exact (abs_sub_le _ _ _).trans (add_le_add ht (ih (by omega) hv))

end AH.Tie
