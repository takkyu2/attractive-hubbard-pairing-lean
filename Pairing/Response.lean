module

public import Pairing.Variation
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Identification with the microscopic Peierls phase

The factor 1/4 in the response comes from the charge of a pair. The
potential contains the real logarithm of a strictly positive real trace.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace

namespace AH

variable {X I : Type} [Fintype X] [AddCommGroup X]
variable (δ : I → X) (t U μ β : ℝ) (i : I) (p : Bool)

def change (B : Op X) (a : ℝ) :=
  (1 - Complex.exp (a * Complex.I)) • complexify B +
    (1 - Complex.exp ((-a : ℂ) * Complex.I)) • complexify Bᵀ

omit [Fintype X] [AddCommGroup X] in
theorem change_eq (B : Op X) (a : ℝ) :
    change B a = ((1-Real.cos a : ℝ) : ℂ) • complexify (B + Bᵀ) +
      ((Real.sin a : ℂ) * Complex.I) • complexify (Bᵀ-B) := by
  ext
  simp only [change, Matrix.add_apply, Matrix.smul_apply, complexify, Matrix.map_apply,
    Matrix.sub_apply, smul_eq_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one]
  ring

theorem dia_symm : (dia δ t i).IsSymm := by
  rw [IsSymm, dia, transpose_add, transpose_add, transpose_add, transpose_transpose,
    transpose_transpose]
  abel

theorem skew_t (s : Bool) : (skew δ t i s)ᵀ = -skew δ t i s := by
  rw [skew, transpose_sub, transpose_transpose, neg_sub]

theorem current_t : (current δ t i p)ᵀ = -current δ t i p := by
  cases p <;> simp only [current, Bool.false_eq_true, ↓reduceIte, transpose_sub,
    transpose_add, skew_t] <;> abel

variable [Fintype I]

theorem phases (a : ℝ) :
    twisted δ t U μ i p a = complexify (H δ t U μ) +
      change (forward δ t i false) a + change (forward δ t i true) (if p then -a else a) := by
  cases p <;> simp only [twisted, field, dia, current, skew, change_eq, Bool.false_eq_true,
    ↓reduceIte, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, ← Flux.embed_eq, map_add,
    map_sub] <;> module

theorem hermitian (a : ℝ) : (twisted δ t U μ i p a).IsHermitian :=
  Flux.field_hermitian (H_symm δ t U μ) (dia_symm δ t i).eq (current_t δ t i p) a

theorem twisted_trace (a : ℝ) :
    0 < (exp ((-β) • twisted δ t U μ i p a)).trace.re ∧
    (exp ((-β) • twisted δ t U μ i p a)).trace.im = 0 :=
  Flux.trace_positive ((hermitian δ t U μ i p a).smul
    (show IsSelfAdjoint (-β) by simp [IsSelfAdjoint]))

theorem fluxFree_derivs (L : ℕ) (hβ : 0 < β) :
    HasDerivAt (fluxFree δ t U μ β i p L) 0 0 ∧
    HasDerivAt (deriv (fluxFree δ t U μ β i p L))
      (kubo (H δ t U μ) (dia δ t i) (current δ t i p) β / (2 * L : ℝ)^2) 0 :=
  response_derivs (H_symm _ _ _ _) (dia_symm _ _ _) (current_t _ _ _ _) hβ _

theorem response_eq {L : ℕ} (hL : 0 < L) (hβ : 0 < β) :
    response δ t U μ β i p L =
      (avg δ t U μ β (dia δ t i) +
        β * form ((-β) • H δ t U μ) (current δ t i p) / Z δ t U μ β) /
      (4 * Fintype.card X) := by
  rw [response, (fluxFree_derivs δ t U μ β i p L hβ).2.deriv, kubo, avg, Z, heat, add_div]
  have hv : 0 < (Fintype.card X : ℝ) := by positivity
  have hz : 0 < (exp ((-β) • H δ t U μ)).trace := Z_pos δ t U μ β
  field_simp
  ring

theorem diamagnetic {L : ℕ} (hL : 0 < L) (hβ : 0 < β) :
    response δ t U μ β i p L ≤ avg δ t U μ β (dia δ t i) / (4 * Fintype.card X) := by
  rw [response_eq δ t U μ β i p hL hβ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hβ.le
      (form_nonpos ((H_symm δ t U μ).smul (-β)) (current_t δ t i p))) (Z_pos _ _ _ _ _).le)

end AH
