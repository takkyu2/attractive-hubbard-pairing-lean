module

public import Pairing.TrioFees
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform scan and one-path charge bounds at every allowed radius -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Sweep.Beacon Sweep.Panel Filter Topology

variable {d M K A k s L n m : ℕ} {H η R z y x ν t U β ε : ℝ}
local notation "d₆" => (d:ℝ)
local notation "k₆" => (k:ℝ)
local notation "λ₆" => (fixedFee d k M K H η)
local notation "χ₆" => (pulseFee d k M K s H y)
local notation "Ω₆" => (walkError d k M K s H η 8 z y x)
local notation "Π₆" => (4*M*H*degree d*x)

variable {q W a Z h : ℕ} {b' : ℝ}

theorem pay_path {r b : ℝ} (hf : λ₆ ≤ 1/3) (hc : χ₆ ≤ 1/3)
    (hm : Π₆ ≤ 1/3) (hz : z ≤ 12/y^199) (hη : 0 ≤ η)
    (hb : r+32*d₆*k₆+1 ≤ b) :
    (1+6*η)^K * Real.exp (r+Ω₆) ≤ Real.exp b := by
  have he := split_charge (d := d) (k := k) (M := M) (K := K) (H := H)
    (η := η) (s := s) (x := x) hz
  have hp := pow_le_pow_left₀ (by positivity) ((add_comm (1:ℝ) (6*η)).trans_le
    (Real.add_one_le_exp _)) K
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [he,hf,hc,hm,hb])

theorem fixed_pair (d M : ℕ) (H : ℝ) :
    ∀ᶠ K in atTop, ∀ᶠ η in 𝓝[>] (0:ℝ),
      fixedFee d 0 M K H η ≤ 1/3 ∧ fixedFee d 1 M K H η ≤ 1/3 ∧
      0 < η ∧ η ≤ 1/2 ∧ η*H ≤ 1 := by
  have hi : Tendsto (fun η : ℝ => η*H) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using! hid.mul_const H
  filter_upwards [fixed_small d 0 M H (by norm_num : (0:ℝ) < 1/3),
    fixed_small d 1 M H (by norm_num : (0:ℝ) < 1/3)] with K ha hb
  filter_upwards [ha,hb,self_mem_nhdsWithin,nhdsWithin_le_nhds
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),hi.eventually (ge_mem_nhds zero_lt_one)]
    with η h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem pulse_pair (d M K A : ℕ) (H : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ s ≤ A,
      pulseFee d 0 M K s H y ≤ 1/3 ∧ pulseFee d 1 M K s H y ≤ 1/3 := by
  have hp : ∀ᶠ y : ℝ in atTop, ∀ j : Fin (A+1),
      pulseFee d 0 M K j.val H y ≤ 1/3 ∧ pulseFee d 1 M K j.val H y ≤ 1/3 :=
    eventually_all.mpr fun j =>
      ((pulse_small d 0 M K j.val H).eventually (ge_mem_nhds (by norm_num))).and
      ((pulse_small d 1 M K j.val H).eventually (ge_mem_nhds (by norm_num)))
  filter_upwards [hp] with y hy s hs
  exact hy ⟨s,Nat.lt_succ_of_le hs⟩

theorem mesh_price (d M : ℕ) (H U β : ℝ) :
    ∀ᶠ N in atTop, 4*M*H*degree d*(dt N*(β*U/2)) ≤ 1/3 := by
  have he := (Wire.dt_zero.mul_const (β*U/2)).const_mul (4*M*H*degree d)
  rw [zero_mul,mul_zero] at he
  exact he.eventually (ge_mem_nhds (by norm_num))

end AH.Census.Group.Trio
