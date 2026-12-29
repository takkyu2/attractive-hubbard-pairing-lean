module

public import Pairing.GasBlock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the bin count, renewal precision, coupling and mesh in that order -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Census.Group
open Sweep.Panel

variable {d M K : ℕ} {E η D₀ ε : ℝ}

theorem bin_error_limit (d M : ℕ) (E : ℝ) (hε : 0 < ε) :
    ∀ᶠ K in atTop, ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1/2 ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ → binError d M K E η < ε/3 := by
  have hk : Tendsto (fun k : ℕ => binError d M k E 0) atTop (𝓝 0) := by
    have hh := ((tendsto_pow_const_div_const_pow_of_one_lt 1
      (by norm_num : (1:ℝ) < 2)).mul_const (2*E)).const_mul (costFactor d M)
    rw [zero_mul,mul_zero] at hh
    apply hh.congr'
    exact Eventually.of_forall fun k => by unfold binError; ring
  filter_upwards [hk.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/3))] with k hk'
  have h : Tendsto (binError d M k E) (𝓝[>] 0) (𝓝 (binError d M k E 0)) := by
    unfold binError
    exact Continuous.continuousWithinAt (by fun_prop)
  have he := h.eventually (gt_mem_nhds hk')
  obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  exact ⟨min a (1/2),lt_min ha (by norm_num),min_le_right ..,
    fun _ h₁ h₂ => hh ⟨h₁,h₂.trans (min_le_left ..)⟩⟩

theorem accuracy_limit (d M K : ℕ) (E : ℝ) :
    Tendsto (accuracy d K M E) atTop (𝓝 0) := by
  have h₁ := (tendsto_pow_atTop (α := ℝ) (by decide : 48 ≠ 0)).const_div_atTop
    (96*degree d*K)
  have h₂ := (tendsto_pow_atTop (α := ℝ) (by decide : 98 ≠ 0)).const_div_atTop
    (576*(degree d)^3*M*E)
  simpa only [zero_add] using! h₁.add h₂

theorem gas_small (hε : 0 < ε) (hD : 0 < D₀) (hη : 0 < η)
    (hb : binError d M K E η < ε/3) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ t U : ℝ, 0 < t → 0 < U → t/U < ξ →
      Fine D₀ η (dilate t U) ∧ 48 * degree d ≤ dilate t U ∧
      ∀ β : ℝ, ∀ᶠ N : ℕ in atTop, gasError d M K E η (dilate t U) (dt N*(β*U/2)) ≤ ε := by
  obtain ⟨ξ,hξ,hx⟩ := eventually_dilate (P := fun y =>
      Fine D₀ η y ∧ 48 * degree d ≤ y ∧ accuracy d K M E y < ε/6)
    ((eventually_fine hD hη).and ((eventually_ge_atTop _).and
      ((accuracy_limit d M K E).eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/6)))))
  refine ⟨ξ,hξ,fun t U ht hU he => ?_⟩
  obtain ⟨hf,h₁,h₂⟩ := hx t U ht hU he
  refine ⟨hf,h₁,fun β => ?_⟩
  have hh := (Wire.dt_zero.mul_const (β*U/2)).const_mul (M*E*degree d)
  rw [zero_mul,mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (by positivity : (0:ℝ)<ε/6))] with N hn
  unfold gasError
  linarith only [hb,h₂,hn]

end AH.Census.Group
