module

public import Pairing.LinearCuts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Exact separation of the error per scan and the cost per labelled path -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Excess

open Sweep Sweep.Panel Sweep.Beacon Heat

def perSeed (I : Type) [Fintype I] (H η R y ν Δ σ r : ℝ) :=
  Real.exp (ν*Δ + 4*Fintype.card I*R + 10*Fintype.card I*η*H +
    192*degree (Fintype.card I)/y^48) * frontPrice I Δ σ * r

def perScan (d M K s : ℕ) (H η R z y x Z : ℝ) :=
  3*Z*((1+6*η)^K * Real.exp (walkError d 0 M K s H η R z y x))

variable {d l K M s : ℕ} {I : Type} [Fintype I]
  {H η R z y x ν Δ σ r Z : ℝ}

theorem perSeed_nn (I : Type) [Fintype I] (H η R y ν Δ σ : ℝ) (h : 0 ≤ r) :
    0 ≤ perSeed I H η R y ν Δ σ r := by unfold perSeed frontPrice; positivity

theorem perScan_nn (d M K s : ℕ) (H R z y x : ℝ) (h : 0 ≤ η) (hZ : 0 ≤ Z) :
    0 ≤ perScan d M K s H η R z y x Z := by unfold perScan; positivity

theorem split_error (d l M K s : ℕ) (H η R z y x ν Δ : ℝ) :
    ν*l*Δ + walkError d l M K s H η R z y x =
      walkError d 0 M K s H η R z y x +
      l * (ν*Δ + 4*d*R + 10*d*η*H + 192*degree d/y^48) := by
  unfold walkError deletionError innerError accuracy
  push_cast
  ring

local notation "d₀" => Fintype.card I

theorem split_cost (f : Fin l → ℝ) :
    ((1+6*η)^K * Real.exp (ν*l*Δ + walkError d₀ l M K s H η R z y x)) *
      ((frontPrice I Δ σ ^ l * ∏ j, f j) * (Z * (2*r^l) + Z*r^l)) =
    perScan d₀ M K s H η R z y x Z *
      ∏ j, (perSeed I H η R y ν Δ σ r * f j) := by
  rw [split_error,Real.exp_add,Real.exp_nat_mul,perScan,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,perSeed,mul_pow,mul_pow]
  ring

end AH.Census.Group.Excess
