module

public import Pairing.TimedRows
import Mathlib.Tactic.Positivity

/-! # Microscopic observables from one spacetime determinant ensemble -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I)

theorem limit (C : Single X) :
    Tendsto (fun n => ∑ R : Record X n, mass U β R * ((word δ t U μ β i R).val*C).trace^2)
      atTop (𝓝 (heat δ t U μ β * (C ⊗ₖ C)).trace) ∧
    Tendsto (fun n => ∑ R : Record X n, mass U β R * (word δ t U μ β i R).dot.trace^2)
      atTop (𝓝 (Wire.sus ((-β) • H δ t U μ) (skew δ t i true) (skew δ t i false))) := by
  have h := consistent δ t (μ+U/2) β i
  have hd := h.step pin (β*U/2) (β*U/2 * Fintype.card X)
  rw [pin_generator,← skew_up,← skew_down] at hd
  exact record_limit hd (h.at_zero ..) C

def partition (n : ℕ) :=
  ∑ R : Record X n, mass U β R * value (rows δ t U μ β i R)^2

def marked (x y : X) (n : ℕ) :=
  ∑ R : Record X n, mass U β R * value (prepend (jump x y) (rows δ t U μ β i R))^2

def sensitivity (n : ℕ) :=
  ∑ R : Record X n, mass U β R * derivative (rows δ t U μ β i R)^2

theorem partition_limit :
    Tendsto (partition δ t U μ β i) atTop (𝓝 (Z δ t U μ β)) := by
  unfold partition
  simpa only [weight_eq,one_kronecker_one,mul_one,Z] using! (limit δ t U μ β i 1).1

theorem correlation_limit (x y : X) :
    Tendsto (fun n => marked δ t U μ β i x y n / partition δ t U μ β i n) atTop
      (𝓝 (G δ t U μ β x y)) := by
  rw [G,avg,pair_tensor]
  simpa only [marked,signal_eq] using!
    (limit δ t U μ β i (transfer x y)).1.div (partition_limit δ t U μ β i) (Z_pos ..).ne'

theorem stiffness_limit {L : ℕ} (hL : 0 < L) (hβ : 0 < β) :
    Tendsto (fun n => β * sensitivity δ t U μ β i n /
      (partition δ t U μ β i n * Fintype.card X)) atTop
      (𝓝 (stiffness δ t U μ β i L - response δ t U μ β i true L)) := by
  rw [difference _ _ _ _ _ _ hL hβ]
  have hz := Z_pos δ t U μ β
  simpa only [sensitivity,response_eq] using!
    ((limit δ t U μ β i 1).2.const_mul β).div
      ((partition_limit δ t U μ β i).mul_const (Fintype.card X:ℝ)) (by positivity)

end AH.Sweep
