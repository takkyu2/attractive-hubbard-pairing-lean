module

public import Pairing.RampLimit
public import Pairing.LoopExponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # A thermal exponential moment at one time via two pressure comparisons -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace
namespace AH.TimeGauge
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A B : SqR ι} {v : ι → ℝ} {β r N : ℝ} {n : ℕ}

omit [Fintype ι] [Nonempty ι] in
theorem diag_shift (v : ι → ℝ) (r : ℝ) :
    diagonal (fun i => v i - r) = diagonal v - r • (1 : SqR ι) := by
  ext i j
  by_cases he : i = j <;> simp [he]

omit [Nonempty ι] in
theorem sub_const (v : ι → ℝ) (r : ℝ) (A : SqR ι) :
    gauge (fun i => v i - r) A = gauge v A := by
  ext i j
  rw [gauge_apply,gauge_apply,sub_sub_sub_cancel_right]

theorem pressure (ha : A.IsSymm) (hb : B.IsSymm) (hp : 0 < β)
    (h : β * ev B β (A-B) ≤ N*r) :
    (exp ((-β) • B - (N*r) • (1 : SqR ι))).trace ≤ total A β := by
  have he : pot A β - pot B β ≤ ev B β (A-B) := pot_comparison hb.eq ha.eq hp
  have hh := (mul_le_mul_of_nonneg_left he hp.le).trans h
  rw [pot,pot,mul_sub,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne'] at hh
  rw [sub_eq_add_neg,← neg_smul,Second.shift_exp,trace_smul,smul_eq_mul]
  change Real.exp (-(N*r)) * total B β ≤ _
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) (total_pos hb.eq β)) (total_pos ha.eq β),
    Real.log_mul (Real.exp_pos _).ne' (total_pos hb.eq β).ne',Real.log_exp]
  linarith only [hh]

theorem estimate (ha : A.IsSymm) (hp : 0 < β) (hn : 0 < n)
    (v : ι → ℝ) (r : ℝ)
    (h : ∀ D ∈ ({(-β) • A, symmPart (gauge v ((-β) • A))} : Finset (SqR ι)),
      ∃ B : SqR ι, B.IsSymm ∧ D + ((n:ℝ)+n) • diagonal v = (-β) • B ∧
        β*ev B β (A-B) ≤ ((n:ℝ)+n)*r) :
    (weight v * thermal A β).trace ≤ Real.exp r * total A β := by
  let N := (n:ℝ)+n
  have hh (D : SqR ι) (hD : D ∈ ({(-β) • A,symmPart (gauge v ((-β) • A))} : Finset (SqR ι))) :
      (exp (D+N • diagonal (fun i => v i-r))).trace ≤ total A β := by
    obtain ⟨B,hb,he,hc⟩ := h D hD
    rw [diag_shift,smul_sub,smul_smul,← add_sub_assoc]
    change (exp (D+((n:ℝ)+n) • diagonal v - (N*r) • (1 : SqR ι))).trace ≤ _
    rw [he]
    exact pressure ha hb hp hc
  have he := ramp_trace hn (ha.smul (-β)) (fun i => v i-r)
  rw [sub_const] at he
  have h' := he.trans (max_le le_rfl (max_le
    (hh _ (mem_insert_self ..)) (hh _ (mem_insert_of_mem (mem_singleton_self _)))))
  have ht : weight (fun i => v i-r) = Real.exp (-r) • weight v := by
    rw [weight_eq,diag_shift,sub_eq_add_neg,← neg_smul,Second.shift_exp,weight_eq]
  rw [ht,Matrix.smul_mul,trace_smul,smul_eq_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h'
  exact h'

end AH.TimeGauge
