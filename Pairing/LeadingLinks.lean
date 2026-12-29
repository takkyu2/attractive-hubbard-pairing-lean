module

public import Pairing.LargeLinks
public import Pairing.InnerQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A two-sided estimate on the leading coefficient, uniform in the number of cuts -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

open Filter Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {u v : κ → ι}
  {M : SqR ι} {x ε : ℝ}

theorem closed_log {α : Type} {F : Filter α} [F.NeBot]
    {p : α → ℝ} {a : ℝ} (hp : Tendsto p F (𝓝 a))
    (he : ∀ᶠ i in F, p i ≠ 0 ∧ |Real.log (p i) - x| ≤ ε) :
    a ≠ 0 ∧ |Real.log a - x| ≤ ε := by
  have ht : Real.exp (x-ε) ≤ |a| := by
    apply ge_of_tendsto hp.abs
    filter_upwards [he] with i hi
    nth_rw 1 [← Real.exp_log (abs_pos.mpr hi.1)]
    rw [Real.exp_le_exp,Real.log_abs]
    linarith only [(abs_le.mp hi.2).1]
  have hn := abs_pos.mp ((Real.exp_pos _).trans_le ht)
  exact ⟨hn,le_of_tendsto (((hp.log hn).sub_const x).abs) (he.mono fun _ h => h.2)⟩

theorem leading (hu : Function.Injective u)
    (h : ∀ s : ℝ, 1 ≤ s → (raisedLinks M u v s).det ≠ 0 ∧
      |Real.log (raisedLinks M u v s).det - (Fintype.card κ * Real.log s + x)| ≤ ε) :
    (force M u v).det ≠ 0 ∧ |Real.log (force M u v).det - x| ≤ ε := by
  apply closed_log (force_limit M hu v)
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht'
  have ht₀ : 0 < t := ht
  have ht₁ : t ≤ 1 := ht'
  obtain ⟨hn,he⟩ := h t⁻¹ ((one_le_inv₀ ht₀).mpr ht₁)
  refine ⟨mul_ne_zero (pow_ne_zero _ ht₀.ne') hn,?_⟩
  rw [Real.log_mul (pow_ne_zero _ ht₀.ne') hn,Real.log_pow]
  rw [Real.log_inv] at he
  convert he using 2
  ring

end AH.Wick.Clock

namespace AH.Wick.Patch
open GibbsTrace Clock

variable {ι τ σ κ : Type} [Fintype κ]
  {r c : ι → σ} {r' c' : τ → σ} {u v : κ → σ}
  {M M' : SqR σ} {b : ℝ}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype σ] [DecidableEq σ]

theorem forced_ratio {x ε : ℝ}
    (hm : M.det ≠ 0) (hc : (M.submatrix r c).det ≠ 0) (hu : Function.Injective u)
    (h : ∀ a : ℝ, 1 ≤ a → Stable M (raisedLinks M' u v a) r c r' c' b ∧
      ((raisedLinks M' u v a).submatrix r' c').det ≠ 0 ∧
      |Real.log ((raisedLinks M' u v a).submatrix r' c').det -
        (Fintype.card κ * Real.log a + x)| ≤ ε) :
    (force M' u v).det ≠ 0 ∧
      |Real.log (force M' u v).det - (x + exteriorLog M r c)| ≤ ε + 2*(b*burden M r c) := by
  apply leading hu
  intro a ha
  obtain ⟨hs,hd,he⟩ := h a ha
  rw [← add_assoc]
  exact ⟨hs.1,hs.one_color hm hc hd he⟩

end AH.Wick.Patch
