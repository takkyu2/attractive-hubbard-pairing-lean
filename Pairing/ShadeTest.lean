module

public import Pairing.ShadeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Accumulated contact cost for a trajectory with a translated origin -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {t q σ T : ℝ}
variable {p : I → ℝ} {v : I → ℤ}

local notation "d₁" => Fintype.card I

variable {M N A : Type} [Fintype M] [Fintype N] [Fintype A]
  {s : M → ℝ} {l : N → ℝ} {γ a b : ℝ}
local notation "Ω" => Word M I → Word N I → ℝ

variable (τ : A → ℝ) (fee : A → Word M I → Word N I → ℝ) (loc : A → Word M I → Word N I → X)

def signal (p : I → ℝ) (x : X) (m : Word M I) (n : Word N I) :=
  ∑ i, fee i m n * shade g p (τ i) (x + loc i m n)

local notation "S₀" => signal g τ fee loc p
local notation "C₀" => scaleCost I
local notation "H₀" => fun m n => ∑ i, fee i m n / Real.sqrt (τ i) ^ d₁
local notation "A₀" => fun m n => ∑ i, fee i m n

omit [NeZero L] [Fintype M] [Fintype N] in
theorem signal_nn (hf : ∀ i m n, 0 ≤ fee i m n) (x : X) (m : Word M I) (n : Word N I) :
    0 ≤ S₀ x m n :=
  sum_nonneg fun _ _ => mul_nonneg (hf _ _ _) (shade_nn g _ _ _)

omit [NeZero L] [Fintype M] [Fintype N] in
theorem signal_le (hf : ∀ i m n, 0 ≤ fee i m n) (x : X) (m : Word M I) (n : Word N I) :
    S₀ x m n ≤ C₀ * (H₀) m n := by
  rw [signal,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (shade_height g p (τ i) _) (hf i m n)).trans_eq (by ring)

omit [Fintype M] [Fintype N] in
theorem signal_total [Fintype X] (hf : ∀ i m n, 0 ≤ fee i m n) (ht : ∀ i, 1 ≤ τ i)
    (m : Word M I) (n : Word N I) :
    ∑ x, S₀ x m n ≤ C₀ * (A₀) m n := by
  rw [Finset.mul_sum]
  unfold signal
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum,mul_comm C₀]
  exact mul_le_mul_of_nonneg_left (shade_total g p (ht i) _) (hf _ _ _)

omit [NeZero L] in
theorem weighted_mul (s : M → ℝ) (l : N → ℝ) (q a : ℝ) (f : Ω) :
    weighted g s l q (fun m n => a * f m n) = a * weighted g s l q f := by
  simp only [weighted,Finset.mul_sum,mul_assoc]

theorem weighted_signal [Fintype X] (hs : ∀ m, 0 ≤ s m) (hl : ∀ n, 0 ≤ l n)
    (hf : ∀ i m n, 0 ≤ fee i m n) (ht : ∀ i, 1 ≤ τ i) :
    ∑ x, weighted g s l q (S₀ x) ≤ C₀ * ∑ i, weighted g s l q (fee i) := by
  rw [weighted_sum,weighted_sum,← weighted_mul]
  exact weighted_le g hs hl (signal_total g τ fee loc hf ht)

end AH.Census.Group.Heat.Motion
