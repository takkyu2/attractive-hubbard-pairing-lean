module

public import Pairing.MotionTransfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Near-mean lower bound with a uniform constant for each ratio of displacement to diffusion length -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

local notation "d₁" => Fintype.card I
local notation "α₀" => floorMass I

def speed (v : I → ℤ) (T : ℝ) (i : I) := (v i:ℝ)/(2*T)

omit [Fintype I] in
theorem speed_mean (hT : 0 < T) (v : I → ℤ) (i : I) : 2*T*speed v T i = (v i:ℝ) :=
  mul_div_cancel₀ _ (by positivity)

theorem speed_small (hs : 0 < σ) (ht : 2*σ^2 ≤ T)
    (hv : ∀ i, |(v i:ℝ)| ≤ slowness I * σ^2) (i : I) : |speed v T i| ≤ 1/2 := by
  have hp : 0 < T := lt_of_lt_of_le (by positivity) ht
  rw [speed,abs_div,abs_of_pos (show 0 < 2*T by positivity),div_le_iff₀ (by positivity)]
  linarith only [hv i,ht,mul_le_mul_of_nonneg_right (slow_le I) (sq_nonneg σ),sq_nonneg σ]

variable {D : ℝ}

omit [Fintype I] in
theorem speed_close (hs : 0 < σ) (ht : 2*σ^2 ≤ T)
    (hv : ∀ i, |(v i:ℝ)-2*T*p i| ≤ D*σ) (i : I) : |speed v T i-p i| ≤ D/(4*σ) := by
  have hp : 0 < T := lt_of_lt_of_le (by positivity) ht
  have h : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hv i)) hs
  rw [speed,show (v i:ℝ)/(2*T)-p i = ((v i:ℝ) - 2*T*p i)/(2*T) by field_simp,
    abs_div,abs_of_pos (show 0 < 2*T by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht h,mul_le_mul_of_nonneg_right (hv i) hs.le]

def mesh (I : Type) [Fintype I] (u : B → ℝ) :=
  ∑ b, (2*(Fintype.card I:ℝ)*u b)^2

def nearMass (I : Type) [Fintype I] (D : ℝ) := transfer I (floorMass I / 2) D

theorem near_pos (I : Type) [Fintype I] (D : ℝ) : 0 < nearMass I D :=
  transfer_pos I (half_pos (floor_pos I)) D

theorem near_mean (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 1 ≤ σ) (hL : σ ≤ L) (ht : 2*σ^2 ≤ Θ) (ht' : Θ ≤ 4*σ^2)
    (hV : ∀ i, |(v i:ℝ)| ≤ slowness I * σ^2)
    (hm : mesh I u ≤ α₀/(4*σ^d₁))
    (hp : ∀ i, |p i| ≤ 1/2) (hv : ∀ i, |(v i:ℝ)-2*Θ*p i| ≤ D*σ) :
    nearMass I D / σ^d₁ ≤ massAt δ (drift p) u (project g v) := by
  have hσ := zero_lt_one.trans_le hs
  have hT : 0 < Θ := lt_of_lt_of_le (by positivity) ht
  have hw := speed_small hσ ht hV
  have hr (j) : 0 ≤ drift (speed v Θ) j := by linarith only [(drift_range hw j).1]
  have h₁ (b) : u b * intensity (drift (speed v Θ)) ≤ 1 := by
    rw [drift_total,mul_comm]; exact hl b
  have h₂ : loss (drift (speed v Θ)) u = mesh I u := by
    simp only [loss,mesh,drift_total,mul_comm]
  have h := at_mean g hr hu h₁ hs hL ht ht' (speed_mean hT v) hV (h₂.le.trans hm)
  refine transfer_event g hw hp (speed_close hσ ht hv) hu hl hσ hL ht ht'
    (P := fun w => dest δ w = project g v) (fun _ he => he) (half_pos (floor_pos I)).le ?_
  rw [div_div]
  exact h

end AH.Census.Group.Heat.Motion
