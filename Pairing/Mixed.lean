module

public import Pairing.Reflection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Reflection with different real one-colour fields

We need a two-field inequality at zero twist. The scalar multiplying the
on-site squares can be arbitrarily large. All entries can carry signs.
-/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter Topology
open scoped Kronecker Matrix.Norms.Operator

namespace AH.Mixed
variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]

def mixed (A B : Matrix ι ι ℝ) (r : ℝ) (q : α → Matrix ι ι ℝ) : Doubled ι :=
  A ⊗ₖ 1 + 1 ⊗ₖ B + r • ∑ i, q i ⊗ₖ q i

def step (A B : Matrix ι ι ℝ) (r : ℝ) (q : α → Matrix ι ι ℝ) (u : ℝ) : Doubled ι :=
  (1 + u • A) ⊗ₖ (1 + u • B) + (u*r) • ∑ i, q i ⊗ₖ q i

omit [Fintype ι] in
theorem step_eq (A B : Matrix ι ι ℝ) (r : ℝ) (q : α → Matrix ι ι ℝ) (u : ℝ) :
    step A B r q u = 1 + u • mixed A B r q + (u*u) • (A ⊗ₖ B) := by
  simp only [step,mixed,add_kronecker,kronecker_add,smul_kronecker,kronecker_smul,
    one_kronecker_one,smul_add,smul_smul]
  abel

theorem step_limit [Nonempty ι] (A B : Matrix ι ι ℝ) (r : ℝ) (q : α → Matrix ι ι ℝ) :
    Tendsto (fun n => step A B r q (dt n)^n) atTop (𝓝 (exp (mixed A B r q))) := by
  apply product_limit (f := step A B r q)
  · have h := hasDerivAt_id' (0:ℝ)
    rw [funext (step_eq A B r q)]
    have h₁ : HasDerivAt (fun u : ℝ => 1 + u • mixed A B r q) (mixed A B r q) 0 := by
      simpa only [one_smul] using! (h.smul_const (mixed A B r q)).const_add (1 : Doubled ι)
    have h₂ : HasDerivAt (fun u : ℝ => (u*u) • (A ⊗ₖ B)) 0 0 := by
      simpa using! (h.fun_mul h).smul_const (A ⊗ₖ B)
    simpa only [add_zero] using! HasDerivAt.fun_add h₁ h₂
  · simp [step_eq]


def Test (T P Q : Doubled ι) := ∀ X Y : Matrix ι ι ℝ,
  2 * (T * (X ⊗ₖ Y)).trace ≤ (P * (X ⊗ₖ X)).trace + (Q * (Y ⊗ₖ Y)).trace

omit [DecidableEq ι] in
theorem insert {T P Q : Doubled ι} (h : Test T P Q) (A B : Matrix ι ι ℝ) :
    Test (T * (A ⊗ₖ B)) (P * (A ⊗ₖ A)) (Q * (B ⊗ₖ B)) := by
  intro X Y
  simp only [mul_assoc, ← mul_kronecker_mul]
  exact h (A*X) (B*Y)

theorem iter {T P Q : Doubled ι} {r u : ℝ} (h : Test T P Q)
    (A B : Matrix ι ι ℝ) (q : α → Matrix ι ι ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    Test (T * step A B r q u) (P * step A A r q u) (Q * step B B r q u) := by
  intro X Y
  have k := insert h (1 + u • A) (1 + u • B) X Y
  have j := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun i _ => insert h (q i) (q i) X Y) (mul_nonneg hu hr)
  rw [← Finset.mul_sum, sum_add_distrib] at j
  simp only [step, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, trace_add,
    trace_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, trace_sum]
  simp only [← Finset.mul_sum]
  linarith only [k,j]

theorem exp_mixed [Nonempty ι] (A B : Matrix ι ι ℝ) (q : α → Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    2 * (exp (mixed A B r q)).trace ≤ (exp (generator A r q)).trace +
      (exp (generator B r q)).trace := by
  have e (S T : Matrix ι ι ℝ) := (continuous_id.matrix_trace.tendsto _).comp (step_limit S T r q)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (e A B)) ((e A A).add (e B B))
  have he (n k : ℕ) : Test (step A B r q (dt n)^k) (step A A r q (dt n)^k)
      (step B B r q (dt n)^k) := by
    induction k with
    | zero =>
      intro X Y
      simp only [pow_zero,one_mul,trace_kronecker]
      nlinarith [sq_nonneg (X.trace - Y.trace)]
    | succ k ih =>
      simp only [pow_succ]
      exact iter ih A B q hr (by unfold dt; positivity)
  filter_upwards with n
  simpa only [one_kronecker_one, mul_one, Function.comp_apply, id] using he n n 1 1

end AH.Mixed
