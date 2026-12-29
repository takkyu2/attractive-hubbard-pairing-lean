module

public import Pairing.DummyProbe
public import Pairing.ThinSamples
import Mathlib.Tactic.Positivity

/-! # The row and column distributions of a weighted observation -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wick Records

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {n : ℕ}

open Fiber
variable {k : ℕ} {A B : Fin k → Fin n → ℝ} {q h : ℝ}
  {x y : Fin k → X}

def reading (δ : I → X) (t U μ β : ℝ) (i : I) (A B : Fin k → Fin n → ℝ)
    (x y : Fin k → X) (R : Record X n) (a b : Fin k) (s u : Fin n) :=
  A a s * (B b u * distinctRead δ t U μ β i R s u (x a) (y b))

local notation "P" => probMass δ t U μ β i
local notation "K" => reading δ t U μ β i A B x y
local notation "S" => slice δ t U μ β i

theorem tested_cost (ha : Diffuse A h) (hb : Diffuse B h)
    (R : Record X n) (v w : Fin k → Fin n) :
    |(tested (K R) id id v w).det| = draw A v * draw B w * |(S R v w x y).det| := by
  change |(Matrix.of fun a b => A a (v a) * (Matrix.of fun a b => B b (w b) *
    S R v w x y a b) a b).det| = _
  rw [Matrix.det_mul_column (fun a => A a (v a)), Matrix.det_mul_row (fun b => B b (w b)),
    ← mul_assoc,abs_mul]
  exact congrArg (fun r : ℝ => r * |(S R v w x y).det|)
    (abs_of_nonneg (mul_nonneg (ha.draw_nn v) (hb.draw_nn w)))

def subsetCost (δ : I → X) (t U μ β : ℝ) (i : I) (x y : Fin k → X) (E : Finset (Record X n))
    (v w : Fin k → Fin n) :=
  ∑ R ∈ E, probMass δ t U μ β i R * |(slice δ t U μ β i R v w x y).det|

theorem test_sum (ha : Diffuse A h) (hb : Diffuse B h) (E : Finset (Record X n)) :
    ∑ R ∈ E, P R * volume (K R) id id =
      ∑ v, ∑ w, draw A v * draw B w * subsetCost δ t U μ β i x y E v w := by
  simp only [volume,tested_cost ha hb,subsetCost,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun R _ => mul_left_comm _ _ _

theorem reserve_sum (ha : Diffuse A h) (hb : Diffuse B h)
    {E : Finset (Record X n)} {r : Fin k → ℝ} (he : ∀ R ∈ E, Reserve (K R) r) :
    (∑ R ∈ E, P R) * ∏ i, r i ≤
      ∑ v, ∑ w, draw A v * draw B w * subsetCost δ t U μ β i x y E v w := by
  rw [← test_sum ha hb,Finset.sum_mul]
  exact sum_le_sum fun R hr => mul_le_mul_of_nonneg_left
    (Fiber.large (he R hr) id Function.injective_id) (prob_nn ..)

theorem subset_bound (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (hq : 0 < q)
    {E : Finset (Record X n)} (he : ∀ R ∈ E, q ≤ |(spacetime δ t U μ β i R).det|)
    (hp : ∑ R : Record X n, P R ≤ 2*Z δ t U μ β) (v w : Fin k → Fin n) :
    subsetCost δ t U μ β i x y E v w ≤
      2*Z δ t U μ β * (k * (envelope X I β t / q))^k := by
  let C := (k * (envelope X I β t / q))^k
  have hC : 0 ≤ C := by unfold C envelope; positivity
  calc
    _ ≤ ∑ R ∈ E, P R * C := sum_le_sum fun R hr => mul_le_mul_of_nonneg_left
      (slice_bound ht hβ hμ hq (he R hr) v w x y) (prob_nn ..)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _ => prob_nn ..)).trans hp) hC

end AH.Sweep
