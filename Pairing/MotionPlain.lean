module

public import Pairing.MotionInside
public import Pairing.MotionMesh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordinary bridges in a straight tube after paying for a forbidden set only at the centred rates -/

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
variable {𝒮 : Finset (Finset B)} {a R : ℝ}
open Stopping

local notation "d₁" => Fintype.card I
local notation "J₀" => (3*Θ/4)
local notation "α₀" => floorMass I
local notation "y₀" => project g v
local notation "p₀" => speed v Θ

variable {D H : ℝ}

def tubeMass (I : Type) [Fintype I] (D : ℝ) := transfer I (floorMass I/4) D

theorem tube_pos (I : Type) [Fintype I] (D : ℝ) : 0 < tubeMass I D :=
  transfer_pos I (div_pos (floor_pos I) (by norm_num)) D

theorem ordinary_tube (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) (hs : 1 ≤ σ) (hL : σ ≤ L)
    (ht : 2*σ^2 ≤ Θ) (ht' : Θ ≤ 4*σ^2) (hc : Ordered 𝒮) (hj : joins 𝒮 u J₀)
    (hD : D ≤ slowness I * σ) (hv : ∀ i, |(v i:ℝ)| ≤ D*σ)
    (hm : mesh I u ≤ α₀/(4*σ^d₁)) (hH : leak I H ≤ α₀/8) (hR : 2*(H*σ) ≤ L)
    {E : Word B I → Prop}
    (he : restricted (drift p₀) u (fun w => E w ∧ dest δ w = y₀) ≤ α₀/8/σ^d₁) :
    tubeMass I D/σ^d₁ ≤ restricted (fun _ => 1) u
      (fun w => (tube 𝒮 p₀ v u (H*σ) w ∧ ¬E w) ∧ dest δ w = y₀) := by
  have hσ := zero_lt_one.trans_le hs
  have hT : 0 < Θ := lt_of_lt_of_le (by positivity) ht
  have hk (i) : |(v i:ℝ)| ≤ slowness I * σ^2 :=
    (hv i).trans ((mul_le_mul_of_nonneg_right hD hσ.le).trans_eq (by ring))
  have hp := speed_small hσ ht hk
  have hp' (i : I) : |(0 : I → ℝ) i| ≤ 1/2 := by simp
  have hh := inside_end g hp hu hl hs hL ht ht' hc hj (speed_mean hT v) hk hm hH hR he
  have hx := speed_close (p := (0 : I → ℝ)) (D := D) (v := v) hσ ht (fun i => by simpa using hv i)
  rw [← zero_drift]
  exact transfer_event g hp hp' hx hu hl hσ hL ht ht' (y := y₀)
    (fun _ h => h.2) (div_nonneg (floor_pos I).le (by norm_num)) hh

end AH.Census.Group.Heat.Motion
