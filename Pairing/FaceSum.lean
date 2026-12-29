module

public import Pairing.FaceEdge
public import Pairing.SquaredPrice
import Mathlib.Tactic.Positivity

/-! # A bound on the original positive mass using the two projected contributions -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Filter Topology

variable {n m : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
    (e : J ↪ X) (Q : Bits J → Prop) {δ : I → X} {l k ε t U μ β : ℝ}
    {a : Coord n} {S : Finset (Coord n)}

open AH.Census.Group
variable {b : Bin n} {z : State J n} {R : Tape n J} {x y : Bits J} {r u v : ℝ}

open Sweep.Panel
variable {E : Finset (Record X (side n))} (i : I) (P : Bits J → Prop)
local notation "r₀" => readout (shown e (Bin.indices b))
local notation "𝒜" => portion (Bin.cut b 0) δ t U μ β i
local notation "φ₀" => flagged b Q

theorem sum_pair (hT : ∀ T : Record X (side n), 0 ≤ Records.mass U β T)
    (he : ∀ T ∈ E, ∃ x, stamps b (r₀ T) x ∧ Q x) :
    ∑ T ∈ E, original δ t U μ β i T ≤
      2*((∑ T : Record X (side n), Records.mass U β T * (𝒜 (pull e P) T)^2) +
        sample (b.cut 0) δ t U μ β i e b.indices (fun y => ¬P y) φ₀) := by
  let A T := Records.mass U β T * (𝒜 (pull e P) T)^2
  let B T := Records.mass U β T * (𝒜 (pull e (fun y => ¬P y)) T)^2
  unfold sample
  rw [← sum_add_distrib,Finset.mul_sum]
  refine (sum_le_sum (g := fun T => 2*(A T + φ₀ (r₀ T)*B T)) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  · intro T h
    rw [flagged,ite_eq_left (he T h),one_mul]
    exact separation (b.cut 0) δ t U μ β i (pull e P) T (hT T)
  intro T _ _
  exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (hT T) (sq_nonneg _))
    (mul_nonneg (flagged_nn ..) (mul_nonneg (hT T) (sq_nonneg _))))

end AH.Census.Face
