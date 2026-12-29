module

public import Pairing.Mixed
public import Pairing.Response
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# Opposite-spin and common-spin twists

A real two-field inequality at every amplitude implies a signed comparison
of the physical second variations at zero.
-/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace
open scoped Kronecker

namespace AH

variable {X I : Type} [Fintype X] [AddCommGroup X]
variable (δ : I → X) (t U μ β : ℝ) (i : I)

def oneSkew :=
  let A := t • (∑ x, transfer (x + δ i) x)
  Aᵀ - A

theorem skew_up : skew δ t i false = oneSkew δ t i ⊗ₖ 1 := by
  simp only [skew,forward,oneSkew,hop_up,← sum_kron,← smul_kronecker]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sub_apply,transpose_apply,kronecker_apply,Matrix.one_apply,sub_mul,eq_comm]

theorem skew_down : skew δ t i true = (1 : Single X) ⊗ₖ oneSkew δ t i := by
  simp only [skew,forward,oneSkew,hop_down,← kron_sum,← kronecker_smul]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sub_apply,transpose_apply,kronecker_apply,Matrix.one_apply,mul_sub,eq_comm]

variable [Fintype I]

theorem shifted (u v : ℝ) :
    Mixed.mixed (oneColor δ t μ β + u • oneSkew δ t i)
      (oneColor δ t μ β + v • oneSkew δ t i) (β*U) occ =
    (-β) • H δ t U μ + (u • skew δ t i false + v • skew δ t i true) := by
  rw [← generator_eq,skew_up,skew_down]
  simp only [Mixed.mixed,generator,add_kronecker,kronecker_add,smul_kronecker,kronecker_smul]
  abel

theorem trace_unequal (hU : 0 ≤ U) (hβ : 0 ≤ β) (u : ℝ) :
    sectionZ ((-β) • H δ t U μ) (current δ t i true) u ≤
    sectionZ ((-β) • H δ t U μ) (current δ t i false) u := by
  have h := Mixed.exp_mixed (oneColor δ t μ β + u • oneSkew δ t i)
    (oneColor δ t μ β + (-u) • oneSkew δ t i) occ (mul_nonneg hβ hU)
  have e (v : ℝ) : generator (oneColor δ t μ β + v • oneSkew δ t i) (β*U) occ =
      (-β) • H δ t U μ + v • current δ t i false := by
    simpa only [current,Bool.false_eq_true,↓reduceIte,smul_add] using! shifted δ t U μ β i v v
  rw [shifted, e, e, neg_smul u (skew δ t i true), ← sub_eq_add_neg, ← smul_sub] at h
  have et : (exp ((-β) • H δ t U μ + (-u) • current δ t i false)).trace =
      (exp ((-β) • H δ t U μ + u • current δ t i false)).trace := by
    conv_rhs => rw [← trace_transpose,← Matrix.exp_transpose,transpose_add,transpose_smul,
      transpose_smul,(H_symm _ _ _ _).eq,current_t,smul_neg,← neg_smul]
  rw [et] at h
  exact (show ∀ a b : ℝ, 2*a ≤ b+b → a ≤ b from fun _ _ h => by linarith) _ _ h

theorem spin_le_pair (hU : 0 ≤ U) (hβ : 0 < β) {L : ℕ} (hL : 0 < L) :
    response δ t U μ β i true L ≤ stiffness δ t U μ β i L := by
  rw [stiffness, response_eq _ _ _ _ _ _ _ hL hβ, response_eq _ _ _ _ _ _ _ hL hβ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply add_le_add_right
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (form_le (trace_unequal δ t U μ β i hU hβ.le)) hβ.le)
    (Z_pos _ _ _ _ _).le

end AH
