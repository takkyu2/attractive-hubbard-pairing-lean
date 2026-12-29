module

public import Pairing.LeadingLinks
public import Pairing.CutOrder
import Mathlib.Tactic.Ring

/-! # Renormalized determinants for sufficiently large source strength -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace Filter Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {u v : κ → ι}
  {M : SqR ι} {x ε : ℝ}

def cutLog (M : SqR ι) (u v : κ → ι) (s : ℝ) :=
  Real.log (raisedLinks M u v s).det - Fintype.card κ * Real.log s

theorem scaled_limit (M : SqR ι) (hu : Function.Injective u) (v : κ → ι) :
    Tendsto (fun s : ℝ => s⁻¹ ^ Fintype.card κ * (raisedLinks M u v s).det)
      atTop (𝓝 (force M u v).det) := by
  simpa only [Function.comp_def,inv_inv] using
    (force_limit M hu v).comp tendsto_inv_atTop_nhdsGT_zero

theorem scaled_log {s : ℝ} (hs : 1 ≤ s) (hn : (raisedLinks M u v s).det ≠ 0) :
    Real.log (s⁻¹ ^ Fintype.card κ * (raisedLinks M u v s).det) = cutLog M u v s := by
  rw [Real.log_mul (pow_ne_zero _ (inv_ne_zero (zero_lt_one.trans_le hs).ne')) hn,
    Real.log_pow, Real.log_inv,cutLog]
  ring

theorem cut_limit (hu : Function.Injective u) (hn : (force M u v).det ≠ 0)
    (hs : ∀ᶠ s : ℝ in atTop, (raisedLinks M u v s).det ≠ 0) :
    Tendsto (cutLog M u v) atTop (𝓝 (Real.log (force M u v).det)) := by
  refine ((scaled_limit M hu v).log hn).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ), hs] with s h h'
  exact scaled_log h h'

theorem eventual_leading (hu : Function.Injective u)
    (h : ∀ᶠ s : ℝ in atTop, (raisedLinks M u v s).det ≠ 0 ∧ |cutLog M u v s - x| ≤ ε) :
    (force M u v).det ≠ 0 ∧ |Real.log (force M u v).det - x| ≤ ε := by
  apply closed_log (scaled_limit M hu v)
  filter_upwards [eventually_ge_atTop (1:ℝ), h] with s hs he
  refine ⟨mul_ne_zero (pow_ne_zero _ (inv_ne_zero (zero_lt_one.trans_le hs).ne')) he.1,?_⟩
  rw [scaled_log hs he.1]
  exact he.2

end AH.Wick.Clock
