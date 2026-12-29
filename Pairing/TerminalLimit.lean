module

public import Pairing.TerminalTimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Three bounded strings of cuts in the continuous-time limit -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock

variable {n m k : ℕ} {X : Type} [Fintype X]

variable {θ : ℝ}


def tupleFields (a b : ℕ) (x : Fin k → X) (C : Fin m → Single X) (y : Fin k → X) :
    Fin (spanCount k m a b) → Single X :=
  Fin.append (spanTime a (raised x))
    (Fin.append (spanTime b C) (spanTime b (lowered y)))

variable {I : Type} [Fintype I] [AddCommGroup X] (δ : I → X) (t U μ β : ℝ) (i : I)
  (x : Fin k → X) (C : Fin m → Single X) (y : Fin k → X)

omit [AddCommGroup X] in
theorem run_tuple (M : Op X) (a b : ℕ) :
    runTime M (tupleFields a b x C y) =
    M^a * runTime M (raised x) * (M^b * runTime M C * (M^b * runTime M (lowered y))) := by
  refine (run_append M (spanTime a (raised x))
    (Fin.append (spanTime b C) (spanTime b (lowered y)))).trans ?_
  rw [run_append,run_span,run_span,run_span]

def integrated (θ : ℝ) (n : ℕ) :=
  (staged δ t U μ β i (tupleFields (long k m θ n) (short θ n) x C y)).trace

local notation "K" => (fun n => jointStep δ t U μ β i (dt n))
local notation "T" => H δ t U μ

set_option maxHeartbeats 600000 in
theorem terminal_limit (h : θ ∈ Set.Icc (0:ℝ) (1/4)) :
    Tendsto (integrated δ t U μ β i x C y θ) atTop
      (𝓝 (Z δ t U μ β * Supply.marked δ t U μ β (2*θ*β) (ordered C) x y)) := by
  have h₀ : Tendsto K atTop (𝓝 1) := by
    simpa only [Function.comp_def,joint_zero] using!
      ((joint_deriv δ t U μ β i).continuousAt.tendsto.comp Wire.dt_zero)
  have h₁ := Wire.partial_limit (joint_deriv δ t U μ β i) (joint_zero ..)
    (Eventually.of_forall (fun n => show long k m θ n ≤ n from Nat.sub_le n _)) (long_limit k m h)
  have h₂ := Wire.partial_limit (joint_deriv δ t U μ β i) (joint_zero ..)
    (Eventually.of_forall (fun n => by have := short_le h n; omega : ∀ n, short θ n ≤ n))
    (short_limit h)
  have ht := (h₁.mul (run_limit (raised x) K h₀)).mul ((h₂.mul (run_limit C K h₀)).mul
    (h₂.mul (run_limit (lowered y) K h₀)))
  have hp := (continuous_id.matrix_trace.tendsto _).comp ht
  rw [Supply.marked,Supply.middle,show Z δ t U μ β = total T β from rfl,
    ← mul_div_assoc,mul_div_cancel_left₀ _ (total_pos (H_symm ..).eq β).ne']
  have hu : thermal T (β-2*θ*β) = exp ((1-2*θ) • (-β) • T) := by
    rw [thermal,smul_smul]; congr 2; ring
  have hv : thermal T (2*θ*β/2) = exp (θ • (-β) • T) := by
    rw [thermal,smul_smul]; congr 2; ring
  rw [hu,hv,Supply.source,Supply.source,kron_t]
  simp only [Function.comp_def,id_eq,raised_product,lowered_product,twin,mul_assoc] at hp
  simp only [mul_assoc]
  refine hp.congr' ?_
  filter_upwards [eventually_ge_atTop (4*k+2*m)] with n hn
  rw [integrated,staged,← runTime,congrArg dt (split_time k m h hn),run_tuple]
  simp only [mul_assoc]

end AH.Sweep
