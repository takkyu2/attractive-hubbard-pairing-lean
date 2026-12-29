module

public import Pairing.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Choice of a box on the interparticle scale -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH

def cell (K ν : ℝ) := ⌈K / Real.sqrt ν⌉₊
def logCell (K ν : ℝ) := Real.log (cell K ν)
def target (K ν : ℝ) := ν * logCell K ν

theorem cell_four {K ν : ℝ} (hk : 4 ≤ K) (hv : 0 < ν) (h : ν ≤ 1) :
    4 ≤ (cell K ν:ℝ) := by
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hv)]
  linarith only [hk,Real.sqrt_le_one.mpr h]

theorem log_four : 1 ≤ Real.log 4 := by
  have e := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [Real.log_inv] at e
  rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [e]

theorem one_le_logCell {K ν : ℝ} (hk : 4 ≤ K) (hv : 0 < ν) (h : ν ≤ 1) :
    1 ≤ logCell K ν :=
  log_four.trans (Real.log_le_log (by norm_num) (cell_four hk hv h))

theorem choose_width {L d : ℕ} [NeZero L] (hd : d = 2 ∨ d = 3)
    {ν M : ℝ} (hv : 0 < ν) (hw : Real.sqrt (1/ν) ≤ L)
    (hm : 1 ≤ M) (hu : 8192 * (ν*M) ≤ 1) :
    ∃ w : ℕ, 1 ≤ w ∧ w ≤ L ∧
      1 ≤ 65536 * (ν*M) * (w:ℝ)^d ∧ 8192 * (ν*M) * (w:ℝ)^d ≤ 1 := by
  have hL : 1 ≤ L := NeZero.pos L
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hm' := zero_lt_one.trans_le hm
  let P (w : ℕ) := 8192 * (ν*M) * (w:ℝ)^d ≤ 1
  have h1 : P 1 := by simpa [P] using hu
  let w := Nat.findGreatest P L
  have hw1 : 1 ≤ w := Nat.le_findGreatest hL h1
  have hwL : w ≤ L := Nat.findGreatest_le _
  have hwP : P w := Nat.findGreatest_spec hL h1
  refine ⟨w,hw1,hwL,?_,hwP⟩
  have b : ¬P L := by
    have hl := ((Real.sqrt_le_iff.mp hw).2).trans (pow_le_pow_right₀ hL' (by omega : 2 ≤ d))
    rw [div_le_iff₀ hv] at hl
    unfold P
    linarith only [hl,mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (L:ℝ)^d*ν)]
  have hlt : w < L := lt_of_le_of_ne hwL (fun e => b (e ▸ hwP))
  have h2 : ¬P (w+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self w) hlt
  have hwr : 1 ≤ (w:ℝ) := by exact_mod_cast hw1
  have hs : ((w+1:ℕ):ℝ) ≤ 2*w := by push_cast; linarith
  unfold P at h2
  apply (le_of_not_ge h2).trans
  calc
    _ ≤ 8192 * (ν*M) * (2*(w:ℝ))^d := by gcongr
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rcases hd with h|h <;> rw [h] <;> nlinarith [mul_pos hv hm']

end AH
