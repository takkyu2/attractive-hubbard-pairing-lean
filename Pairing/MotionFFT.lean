module

public import Pairing.MotionLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier representation with directed rates -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}

def symbol (r : Dir I → ℝ) (k : Torus I L) :=
  ∑ j, (r j : ℂ) * mode g k (AH.offset δ j)

def factor (r : Dir I → ℝ) (k : Torus I L) (t : ℝ) :=
  ∑ v, (chance r t v : ℂ) * mode g k (direction δ v)

theorem symbol_le (hr : ∀ j, 0 ≤ r j) (k : Torus I L) :
    ‖symbol g r k‖ ≤ intensity r := by
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun j _ => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr _),mode_norm,mul_one]

theorem factor_form (r : Dir I → ℝ) (k : Torus I L) (t : ℝ) :
    factor g r k t = (Real.exp (-(intensity r)*t) : ℂ) * (1+t*symbol g r k) := by
  have he : mode g k 0 = 1 := by simp [mode]
  simp only [factor,chance,Fintype.sum_option,direction,Option.elim,Complex.ofReal_mul,
    Complex.ofReal_one,he,mul_one,mul_assoc,← Finset.mul_sum,symbol]

theorem factor_le (hr : ∀ j, 0 ≤ r j) (k : Torus I L) (ht : 0 ≤ t) :
    ‖factor g r k t‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (subprob r t)
  exact sum_le_sum fun _ _ => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (chance_nn hr ht _),
      mode_norm,mul_one]

variable [Fintype B] {u : B → ℝ}

theorem factor_prod (r : Dir I → ℝ) (k : Torus I L) (u : B → ℝ) :
    ∏ b, factor g r k (u b) = ∑ w, (law r u w : ℂ) * mode g k (dest δ w) := by
  unfold factor
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib,law,Complex.ofReal_prod,mode_dest]

theorem invert (r : Dir I → ℝ) (u : B → ℝ) (y : X) :
    (∑ k, (∏ b, factor g r k (u b)) * conj (mode g k y)) =
      (L:ℂ)^Fintype.card I * massAt δ r u y := by
  simp only [factor_prod,Finset.sum_mul,mul_assoc]
  rw [sum_comm,massAt,Complex.ofReal_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← Finset.mul_sum]
  simp only [mode,orthogonal,g.lay.symm.injective.eq_iff,torus_card,Nat.cast_pow]
  split <;> simp [mul_comm]

end AH.Census.Group.Heat.Motion
