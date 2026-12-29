module

public import Pairing.SplitGate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Isometry of the pair division when the incoming auxiliary site is empty -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Split
open Effective Tensor Copy
variable {X Y : Type} [Fintype X] [Fintype Y]
  {C : Iso X Y} {y : Y} {p q : ℝ}
local notation "L" => Tensor.left (Fock X) (Fock Y)
local notation "R" => Tensor.right (Fock X) (Fock Y)

structure Empty (C : Iso X Y) (y : Y) : Prop where
  pair : R (b y)*C = 0
  defect : R (mismatch y)*C = 0

variable (h : Empty C y)
include h

theorem Empty.undo : R (b y)* (R (b y)ᵀ*C) = C := by
  rw [← Matrix.mul_assoc,← map_mul,pair_empty,site_decomposition,map_add,map_sub,
    map_add,map_add,map_one,Matrix.add_mul,Matrix.sub_mul,Matrix.add_mul,Matrix.add_mul,
    Matrix.one_mul,h.defect,AH.pair,map_mul,Matrix.mul_assoc (R (b y)ᵀ),h.pair]
  simp

theorem Empty.close (x : X) :
    R (b y) * (L (b x) * R (b y)ᵀ * C) = L (b x) * C := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc,← (commute ..).eq,Matrix.mul_assoc,h.undo]

theorem Empty.no_cross (A : Op X) :
    Cᵀ * (L A * (R (b y)ᵀ * C)) = 0 := by
  have hz := congrArg Matrix.transpose h.pair
  rw [transpose_mul,right_t,transpose_zero] at hz
  rw [← Matrix.mul_assoc (L A),(commute ..).eq,Matrix.mul_assoc (R _),
    ← Matrix.mul_assoc,hz,Matrix.zero_mul]

theorem gate_right (p q : ℝ) (x : X) :
    R (b y) * (gate x y p q * C) = p • (gate x y p q * (L (b x) * C)) := by
  rw [← Matrix.mul_assoc (gate x y p q),gate_drop,gate,Matrix.add_mul,Matrix.mul_add,
    ← Matrix.mul_assoc,← (commute ..).eq,Matrix.mul_assoc,h.pair,Matrix.mul_zero,zero_add,
    Matrix.smul_mul,Matrix.mul_smul,h.close]

theorem gate_iso (hp : p^2+q^2 = 1) (x : X) :
    (gate x y p q * C)ᵀ * (gate x y p q * C) = Cᵀ*C := by
  let B := L (stay x q) * C
  let D := L (b x) * R (b y)ᵀ * C
  have h₀ : Bᵀ*D = 0 := by
    unfold B D
    rw [transpose_mul,left_t,stay_t,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mul_assoc (L _),← map_mul,h.no_cross]
  have h₁ : Dᵀ*B = 0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using congrArg Matrix.transpose h₀
  have h₂ : Dᵀ*D = Cᵀ * L (pair x x) * C := by
    unfold D
    rw [transpose_mul,transpose_mul,left_t,right_t,transpose_transpose,← (commute ..).eq,
      Matrix.mul_assoc Cᵀ, Matrix.mul_assoc (L _),h.close,← Matrix.mul_assoc (L _),
      ← map_mul,Matrix.mul_assoc]
    rfl
  have h₃ : Bᵀ*B = Cᵀ*L (stay x q * stay x q)*C := by
    unfold B
    rw [transpose_mul,left_t,stay_t,map_mul]
    simp only [Matrix.mul_assoc]
  have he : gate x y p q * C = B + p • D := by rw [gate,Matrix.add_mul,Matrix.smul_mul]
  rw [he,transpose_add,transpose_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,h₀,h₁,h₂,h₃,smul_zero,
    add_zero,zero_add,smul_smul,← sq p,← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.add_mul,
    ← Matrix.mul_add,← map_smul,← map_add,stay_square hp,map_one,Matrix.mul_one]

end AH.Split
