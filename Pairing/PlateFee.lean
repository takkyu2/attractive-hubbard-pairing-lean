module

public import Pairing.BatchCheck
public import Pairing.QuotaSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying a linear packet cost with the quadratic repair budget -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Plate
open Function QXY QXY.Ray QXY.Dipole Quotas

variable {n : ℕ} {a : Site n} {η H B Z D b δ ζ : ℝ}
  {J Ω : Type} [Fintype J] {μ : Mean Ω}

theorem budget_size (b δ ζ : ℝ) (hz : 0 < ζ) :
    ∃ h : ℕ, 0 < h ∧
      4*(max (Tie.cost (1000000*h) δ ζ b) 0 + 2)+20736+1 ≤ ζ/4*((h:ℝ)^2/4) := by
  let c := b^2/(2*ζ) - Real.log (1-Real.exp (-δ)) + Real.log (Tie.volume ζ)
  let d := 1000000*|b| + 1000000 + |c|
  have hd : 0 ≤ d := by unfold d; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((16*(4*d+20745))/ζ)
  let h := k+1
  have hp : 1 ≤ (h:ℝ) := by exact_mod_cast Nat.succ_pos k
  have hl : 16*(4*d+20745) ≤ (h:ℝ)*ζ :=
    (div_le_iff₀ hz).mp (hk.le.trans (Nat.cast_le.mpr (Nat.le_succ k)))
  have he : Tie.cost (1000000*h) δ ζ b = (1000000*b+1000000)*h+c := by
    unfold Tie.cost Tie.expense c
    push_cast
    ring
  have hu : max (Tie.cost (1000000*h) δ ζ b) 0 ≤ d*h := by
    rw [he]
    refine max_le ?_ (mul_nonneg hd (Nat.cast_nonneg _))
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self b) (Nat.cast_nonneg (α := ℝ) h)
    have h₂ := (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c) hp)
    unfold d
    linarith
  refine ⟨h,Nat.succ_pos k,?_⟩
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) h)]

theorem gamma_size : 1296 * Real.exp (-(20736:ℝ)) ≤ 1/16 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith [Real.add_one_le_exp 20736]

theorem radius_size (h m : ℕ) (hδ : 0 < δ) (M : ℝ) :
    ∃ R : ℕ, Tie.Window m R δ ∧ (m:ℝ)+h ≤ R ∧ M ≤ R := by
  obtain ⟨R,hr⟩ := exists_nat_gt (max (max (2*(m:ℝ)^2/δ) ((m:ℝ)+h)) M)
  obtain ⟨hh,hm⟩ := max_lt_iff.mp hr
  obtain ⟨hc,hk⟩ := max_lt_iff.mp hh
  have hp : 0 < (R:ℝ) := lt_of_le_of_lt (by positivity : 0 ≤ 2*(m:ℝ)^2/δ) hc
  exact ⟨R,⟨by exact_mod_cast hp,by rw [mul_comm δ]; exact ((div_lt_iff₀ hδ).mp hc).le,hδ⟩,
    hk.le,hm.le⟩

end AH.Plate
