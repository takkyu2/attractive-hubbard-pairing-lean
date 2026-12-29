module

public import Pairing.PricingReady
public import Pairing.EditionLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A fixed coupling interval followed by arbitrarily fine time grids -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Pricing
open Records

open Filter Topology Sweep Sweep.Panel Fibre Fibre.Lane
variable {d N M A R K B D k : ℕ} {E H η ε q y x b u t U β ξ : ℝ}
local notation "e₄" => threshold q D k

variable {l₉ : ℕ}
local notation "e₀" => dilate t U
local notation "f₁" => Calibrated d M A R N K D k H E η u q e₀

theorem range (d M A R N D k : ℕ) (H E : ℝ) (hq : 0 < q) (hq' : q ≤ 1) :
    ∀ᶠ K in atTop, ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ u : ℝ, 0 < u →
      ∃ r : ℝ, 0 < r ∧ ∀ t U : ℝ, 0 < t → 0 < U → t/U < r →
        Calibrated d M A R N K D k H E η u q (dilate t U) := by
  have he := threshold_pos hq D k
  filter_upwards [bins_small d R N E (show 0 < threshold q D k/3 by positivity)] with K hs
  filter_upwards [hs,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/12))] with η hh h₀ h₁
  intro u hu
  exact eventually_dilate (prepared hu hq hq' h₀ (by linarith only [h₁]) hh)

theorem Calibrated.mesh (a : f₁) (hU : 0 < U) (hβ : 0 < β) :
    ∀ᶠ n in atTop, (∃ L h, GapScales (dt (side n)*(β*U/2)) e₀ L h) ∧
      fee d M A R N K H E η e₀ (dt (side n)*(β*U/2)) ≤ e₄ := by
  have hp : 1 ≤ e₀ := (by norm_num : (1:ℝ) ≤ 1024).trans a.large
  have ht : Tendsto (fun n => dt (side n)*(β*U/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using!
      ((Wire.dt_zero.comp Edition.mesh_limit).mul_const (β*U/2))
  filter_upwards [ht.eventually a.price,
    ht.eventually (ge_mem_nhds (by have := zero_lt_one.trans_le hp; positivity : 0 < 1/e₀))]
    with n he hn
  exact ⟨gap_scales (by unfold dt side; positivity) hp hn,he⟩

end AH.Census.Group.Pricing
