module

public import Pairing.TrioScan
public import Pairing.GasPrecision
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separate window, hopping and fine-mesh errors in the path charge -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Sweep.Beacon Sweep.Panel Filter Topology

variable {d M K A k s L n m : ℕ} {H η R z y x ν t U β ε : ℝ}
local notation "d₆" => (d:ℝ)
local notation "k₆" => (k:ℝ)
local notation "K₆" => (K:ℝ)
local notation "Ω₆" => (walkError d k M K s H η 8 z y x)
local notation "Π₆" => (4*M*H*degree d*x)

def fixedFee (d k M K : ℕ) (H η : ℝ) :=
  6*η*K + 10*d*η*k*H + 2*d*(1+5*η)*M*(K*(2*H/2^K))

def pulseFee (d k M K s : ℕ) (H y : ℝ) :=
  (4*d*(8*K))*(12/y^199) +
    2*(accuracy d K M H y + (accuracy d (K+k) M H y + ((s:ℝ)/y^800)/2))

local notation "λ₆" => (fixedFee d k M K H η)
local notation "χ₆" => (pulseFee d k M K s H y)

theorem split_charge (hz : z ≤ 12/y^199) :
    6*η*K+Ω₆ ≤ 32*d₆*k₆ + λ₆ + χ₆ + Π₆ := by
  have he := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 4*d₆*(8*K₆))
  unfold walkError deletionError innerError fixedFee pulseFee
  linarith only [he]

theorem fixed_small (d k M : ℕ) (H : ℝ) (he : 0 < ε) :
    ∀ᶠ K in atTop, ∀ᶠ η in 𝓝[>] (0:ℝ), fixedFee d k M K H η ≤ ε := by
  have hs : Tendsto (fun K : ℕ => fixedFee d k M K H 0) atTop (𝓝 0) := by
    have hl := ((tendsto_pow_const_div_const_pow_of_one_lt 1
      (by norm_num : (1:ℝ) < 2)).mul_const (2*H)).const_mul (2*(d:ℝ)*M)
    rw [zero_mul,mul_zero] at hl
    refine hl.congr' (Eventually.of_forall fun _ => ?_)
    unfold fixedFee
    ring
  filter_upwards [hs.eventually (gt_mem_nhds he)] with K hK
  have hc : Tendsto (fixedFee d k M K H) (𝓝[>] 0) (𝓝 (fixedFee d k M K H 0)) := by
    unfold fixedFee; exact Continuous.continuousWithinAt (by fun_prop)
  exact hc.eventually (ge_mem_nhds hK)

theorem pulse_small (d k M K s : ℕ) (H : ℝ) :
    Tendsto (pulseFee d k M K s H) atTop (𝓝 0) := by
  have hp := ((tendsto_pow_atTop (by decide : 199 ≠ 0)).const_div_atTop
    (12:ℝ)).const_mul (4*(d:ℝ)*(8*K))
  have hh := ((tendsto_pow_atTop (by decide : 800 ≠ 0)).const_div_atTop (s:ℝ)).div_const 2
  simpa only [mul_zero,zero_div,add_zero] using! hp.add
    (((accuracy_limit d M K H).add ((accuracy_limit d M (K+k) H).add hh)).const_mul 2)

end AH.Census.Group.Trio
