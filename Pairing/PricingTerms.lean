module

public import Pairing.GasPrecision
public import Pairing.ShieldPrices
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Error accounts for all four determinant comparisons and the two time bands -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Pricing
open Records

open Filter Topology Sweep Sweep.Panel Fibre Fibre.Lane
variable {d N M A R K B D k : ℕ} {E H η ε q y x b u t U β ξ : ℝ}

def fee (d M A R N K : ℕ) (H E η y x : ℝ) :=
  let e := Beacon.innerError d M A H y x
  let f := binError d R K E η
  2*(e+e+(y/y^800)/2) + Photo.cost (R+R) y + 2*f + 2*f + N*(12*η)

def core (d M A R : ℕ) (H y : ℝ) :=
  4*accuracy d M A H y + y/y^800 + Photo.cost (R+R) y

def bins (d R N K : ℕ) (E η : ℝ) := 4*binError d R K E η + N*(12*η)

def slope (d A : ℕ) (H x : ℝ) := 4*(A*H*degree d*x)

local notation "e₃" => fee d M A R N K H E η y x
local notation "e₅" => core d M A R H y
local notation "e₆" => bins d R N K E η
local notation "e₇" => slope d A H x

theorem split_fee : e₃ = e₅ + e₆ + e₇ := by
  unfold fee core bins slope Beacon.innerError
  ring

theorem core_zero (d M A R : ℕ) (H : ℝ) :
    Tendsto (core d M A R H) atTop (𝓝 0) := by
  have hh : Tendsto (fun y : ℝ => y/y^800) atTop (𝓝 0) := by
    refine ((tendsto_pow_atTop (by decide : 799 ≠ 0)).const_div_atTop (1:ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    rw [show (800:ℕ) = 799+1 by rfl,pow_succ]
    exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by ring)
  have hp := ((tendsto_pow_atTop (by decide : 99 ≠ 0)).const_div_atTop (6:ℝ)).const_mul
    ((R+R:ℕ):ℝ)
  simpa only [core,Photo.cost,mul_zero,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
    using! (((accuracy_limit d A M H).const_mul 4).add hh).add
      ((hp.const_mul 240).add ((hp.pow 2).const_mul 480))

theorem bins_small (d R N : ℕ) (E : ℝ) (he : 0 < ε) :
    ∀ᶠ K in atTop, ∀ᶠ η in 𝓝[>] (0:ℝ), bins d R N K E η < ε := by
  have h := bin_error_limit d R E (show 0 < ε/4 by positivity)
  filter_upwards [h] with K hk
  obtain ⟨a,ha,_,hh⟩ := hk
  have hp : Tendsto (fun η : ℝ => (N:ℝ)*(12*η)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using! (hi.const_mul 12).const_mul (N:ℝ)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ge_mem_nhds ha),
    hp.eventually (gt_mem_nhds (by positivity : 0 < ε/2))] with η h₁ h₂ h₃
  unfold bins
  linarith only [he,hh η h₁ h₂,h₃]

end AH.Census.Group.Pricing
