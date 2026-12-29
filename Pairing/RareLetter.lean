module

public import Pairing.Held
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Near-exact price of a rare letter, including vanishing weights -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census
open GibbsTrace Wire

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem vanishes {A : SqR ι} (h : Bound A 0) : A = 0 := by
  ext i j
  exact abs_nonpos_iff.mp ((single_le_sum
    (fun k _ => abs_nonneg (A i k)) (mem_univ j)).trans (h.1 i))

theorem rare (ι : Type) [Fintype ι] [DecidableEq ι] {Z l : ℝ} (hz : 0 < Z) (hl : 1 < l) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (A : SqR ι) (p : ℝ), N = m+m →
    0 ≤ p → Bound A p → Priced m Z (l * p) A := by
  have hl' : 0 < l := zero_lt_one.trans hl
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr hl'.le) (inv_lt_one_of_one_lt₀ hl)).const_mul (Fintype.card ι:ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hz),eventually_gt_atTop (0:ℕ)]
    with N hN hn m A p he hp ha
  rcases hp.eq_or_lt with h|h
  · subst p
    refine ⟨0,by simp [vanishes ha],?_⟩
    have hm : m ≠ 0 := by omega
    simp [zero_pow hm,hz.le]
  let B := (l*p)⁻¹ • A
  have hb : Bound B l⁻¹ := by
    simpa only [B,mul_inv, mul_assoc,
      inv_mul_cancel₀ h.ne',mul_one] using ha.smul (inv_nonneg.mpr (mul_pos hl' h).le)
  refine ⟨B,(smul_inv_smul₀ (mul_pos hl' h).ne' A).symm,?_⟩
  have hh := trace_bound (power_bound (hb.mul hb.transp (by positivity)
    (by positivity)) (by positivity) m)
  rw [mul_pow,← pow_add,← he] at hh
  exact hh.trans hN

end AH.Census
