module

public import Pairing.TrioError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One common bound for the unlabelled scan and for a flight in any time interval -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Sweep.Beacon Sweep.Panel Filter Topology

variable {d M K A k s L n m : ℕ} {H η R z y x ν t U β ε : ℝ}
local notation "d₆" => (d:ℝ)
local notation "Δ₆" => (dt (side n)*(β*scale t U))
local notation "x₆" => (dt (side n)*(β*U/2))
local notation "Y₆" => dilate t U

variable {q W a Z h : ℕ} {b' : ℝ}
local notation "𝒵₃" => (L*Δ₆)

structure Paid (d M K A : ℕ) (H η y x : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1/2
  product : η*H ≤ 1
  window : (fixedFee d 0 M K H η ≤ 1/3 ∧ fixedFee d 1 M K H η ≤ 1/3)
  localCost : ∀ s ≤ A, pulseFee d 0 M K s H y ≤ 1/3 ∧ pulseFee d 1 M K s H y ≤ 1/3
  mesh : 4*M*H*degree d*x ≤ 1/3

variable (hp : Paid d M K A H η (dilate t U) (dt (side n)*(β*U/2)))
  (ht : 0 < t) (hU : 0 < U) (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)
include hp ht hU hg

theorem Paid.flight (hd : d ≤ 3) (hm : ν*H+97 ≤ (m:ℝ)) (hs : s ≤ A) :
    (1+6*η)^K * Real.exp (ν*H+walkError d 1 M K s H η 8 𝒵₃ Y₆ x₆) ≤ Real.exp m := by
  refine pay_path hp.window.2 (hp.localCost s hs).2 hp.mesh
    (lag_bound (physical_scale n ht hU β) hg) hp.pos.le ?_
  have h₁ : d₆ ≤ 3 := by exact_mod_cast hd
  push_cast
  linarith only [hm,h₁]

theorem Paid.scan (hs : s ≤ A) :
    (1+6*η)^K * Real.exp (walkError d 0 M K s H η 8 𝒵₃ Y₆ x₆) ≤ Real.exp 1 := by
  simpa only [zero_add] using pay_path (r := 0) (b := 1) hp.window.1 (hp.localCost s hs).1
    hp.mesh (lag_bound (physical_scale n ht hU β) hg) hp.pos.le (by norm_num)

end AH.Census.Group.Trio
