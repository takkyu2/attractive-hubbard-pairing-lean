module

public import Pairing.PricingRange
public import Pairing.MeterRare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choose the threshold resolution and screening scale before fixing volume or temperature -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Pricing
open Records

open Filter Topology Sweep Sweep.Panel Fibre Fibre.Lane
variable {d N M A R K B D k : ℕ} {E H η ε q y x b u t U β ξ : ℝ}

variable {l₉ : ℕ}
local notation "f₀" => Calibrated d M A R N K D k H E η u q y

open Veil
variable {p : ℝ} {m j r : ℕ}

structure Screening (B M K : ℕ) (H p q y : ℝ) : Prop where
  target : 0 < p
  pos : 0 < q
  small : q ≤ 1
  price : 3*(Lens.charge B M:ℝ)*q ≤ tighten p
  floor : 1024 ≤ root y
  within : root y ≤ y
  wide : 256*H ≤ y
  high : 8/root y ≤ q^(K+10)

theorem screening (B M K : ℕ) (H : ℝ) (hp : 0 < p) :
    ∃ q r : ℝ, 0 < r ∧ ∀ t U : ℝ, 0 < t → 0 < U → t/U < r →
      Screening B M K H p q (dilate t U) := by
  let a : ℝ := 3*Lens.charge B M
  let q := min 1 (tighten p/(a+1))
  have ha : 0 ≤ a := by unfold a; positivity
  have hq : 0 < q := by unfold q tighten; positivity
  have hv : a*q ≤ tighten p := by
    have h : q ≤ tighten p/(a+1) := min_le_right ..
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨q,eventually_dilate ?_⟩
  filter_upwards [root_top.eventually (eventually_ge_atTop 1024),
    eventually_gt_atTop (0:ℝ),eventually_ge_atTop (256*H),
    (root_top.const_div_atTop 8).eventually (ge_mem_nhds
      (show 0 < q^(K+10) by positivity))] with y hy hpos hw hh
  have hb : 1 ≤ root y := by linarith
  exact ⟨hp,hq,min_le_left ..,hv,hy,(le_self_pow₀ hb (by decide : 16 ≠ 0)).trans_eq
    (root_eq hpos),hw,hh⟩

theorem resolution (hq : 0 < q) (D : ℕ) :
    ∃ j : ℕ, j ≠ 0 ∧ 1 ≤ q^D * j := by
  have he : 0 < q^D := by positivity
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / q^D)
  rw [div_lt_iff₀ he,mul_comm] at hj
  exact ⟨j,fun hz => by rw [hz] at hj; norm_num at hj,hj.le⟩

local notation "g₀" => Screening B M K H p q y

theorem Screening.nearby (a : g₀) (hr : r ≤ K) :
    1/root y ≤ q^(r+4) := by
  have ht : 0 < root y := by linarith only [a.floor]
  exact (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 8) ht.le).trans
    (a.high.trans (pow_le_pow_of_le_one a.pos.le a.small (by omega)))

end AH.Census.Group.Pricing
