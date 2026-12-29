module

public import Pairing.PricingMargin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selection of the path tolerances independently of volume and temperature -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Pricing
open Records

open Filter Topology Sweep Sweep.Panel Fibre Fibre.Lane
variable {d N M A R K B D k : ℕ} {E H η ε q y x b u t U β ξ : ℝ}
local notation "e₄" => threshold q D k
local notation "e₆" => bins d R N K E η

variable {l₉ : ℕ}

structure Calibrated (d M A R N K D k : ℕ) (H E η u q y : ℝ) : Prop where
  small : 0 < η
  fine : 12*η ≤ 1
  renewal : Fine u η y
  large : 1024 ≤ y
  axis : 48*degree d ≤ y
  sparse : 12/y^99 ≤ 1
  height : 256 ≤ root y
  power : root y ^ 16 = y
  margin : Socket.Margin q (root y) y (threshold q D k) D k
  tolerance : 0 < threshold q D k
  price : ∀ᶠ x in 𝓝 (0:ℝ), fee d M A R N K H E η y x ≤ threshold q D k


theorem prepared (hu : 0 < u) (hq : 0 < q) (hq' : q ≤ 1)
    (he : 0 < η) (hh : 12*η ≤ 1) (hs : e₆ < e₄/3) :
    ∀ᶠ z in atTop, Calibrated d M A R N K D k H E η u q z := by
  have hp := threshold_pos hq D k
  have h₁ := core_zero d M A R H
  have h₂ := (tendsto_pow_atTop (by decide : 99 ≠ 0)).const_div_atTop (12:ℝ)
  have hm := margin D k hq hq'
  filter_upwards [hm,h₁.eventually (ge_mem_nhds (by positivity : 0 < e₄/3)),
    eventually_ge_atTop 1024,eventually_ge_atTop (48*degree d),eventually_fine hu he,
    h₂.eventually (ge_mem_nhds zero_lt_one)] with z ⟨h₃,h₄,h₅⟩ hb hl hd hf ht
  refine ⟨he,hh,hf,hl,hd,ht,h₃,h₄,h₅,hp,?_⟩
  have hz : Tendsto (slope d A H) (𝓝 0) (𝓝 0) := by
    have hi : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0) := tendsto_id
    have hv := (hi.const_mul ((A:ℝ)*H*degree d)).const_mul 4
    simpa only [id_eq,mul_zero] using! hv
  filter_upwards [hz.eventually (ge_mem_nhds (by positivity : 0 < e₄/3))] with z' hz'
  rw [split_fee]
  linarith only [hs,hb,hz']

end AH.Census.Group.Pricing
