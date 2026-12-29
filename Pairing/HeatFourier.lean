module

public import Pairing.HeatStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inhomogeneous tilted walks on a product of finite cycles -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {ξ : I → ℝ} {t : ℝ}

local notation "d₀" => (Fintype.card I : ℝ)
variable [Fintype B] {u : B → ℝ} {σ : ℝ}
local notation "Θ" => ∑ b, u b

def run (u : B → ℝ) (ξ : I → ℝ) (s : Word B I) := ∏ b, tilt (u b) ξ (s b)

def dest (δ : I → X) (s : Word B I) := ∑ b, direction δ (s b)

def kernel (δ : I → X) (u : B → ℝ) (ξ : I → ℝ) (y : X) :=
  ∑ s, if dest δ s = y then run u ξ s else 0

theorem run_nn (hu : ∀ b, 0 ≤ u b) (ξ : I → ℝ) (s : Word B I) : 0 ≤ run u ξ s :=
  prod_nonneg fun b _ => mul_nonneg (poisson_nn (hu b) _) (Real.exp_pos _).le

theorem kernel_nn (hu : ∀ b, 0 ≤ u b) (ξ : I → ℝ) (y : X) : 0 ≤ kernel δ u ξ y :=
  sum_nonneg fun _ _ => by split; exact run_nn hu _ _; exact le_rfl

theorem mode_dest (k : Torus I L) (s : Word B I) :
    mode g k (dest δ s) = ∏ b, mode g k (direction δ (s b)) := by
  unfold dest
  induction (univ : Finset B) using Finset.induction_on with
  | empty => simp [mode]
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi,← ih,mode,map_add,wave_add]
    rfl

theorem factors (k : Torus I L) (u : B → ℝ) (ξ : I → ℝ) :
    ∏ b, multiplier g k (u b) ξ =
      ∑ s : Word B I, (run u ξ s : ℂ) * mode g k (dest δ s) := by
  unfold multiplier
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib,run,Complex.ofReal_prod,mode_dest]

theorem transform (u : B → ℝ) (ξ : I → ℝ) (y : X) :
    (∑ k, (∏ b, multiplier g k (u b) ξ) * conj (mode g k y)) =
      (L:ℂ)^Fintype.card I * kernel δ u ξ y := by
  simp only [factors,Finset.sum_mul,mul_assoc]
  rw [sum_comm,kernel,Complex.ofReal_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← Finset.mul_sum]
  simp only [mode,orthogonal,g.lay.symm.injective.eq_iff,torus_card,Nat.cast_pow]
  split <;> simp [mul_comm]

end AH.Census.Group.Heat
