module

public import Pairing.Equilibrium
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Spin reflection and insertions at arbitrary imaginary times
The positive tests are tensor squares. The Euler factors have the exact first
derivative required by the microscopic generator. No entrywise positivity is used.
-/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter Topology
open scoped Kronecker Matrix.Norms.Operator

namespace AH

section Kron
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]

omit [Fintype ι] [Fintype κ] in
theorem sum_kron (p : α → Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    (∑ i, p i) ⊗ₖ B = ∑ i, p i ⊗ₖ B := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

omit [Fintype ι] [Fintype κ] in
theorem kron_sum (A : Matrix ι ι ℝ) (q : α → Matrix κ κ ℝ) :
    A ⊗ₖ (∑ j, q j) = ∑ j, A ⊗ₖ q j := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

abbrev Doubled (ι : Type) := Matrix (ι × ι) (ι × ι) ℝ
def RP (T : Doubled ι) := ∀ B : Matrix ι ι ℝ, 0 ≤ (T * (B ⊗ₖ B)).trace

theorem RP.add {S T : Doubled ι} (h : RP S) (k : RP T) : RP (S+T) := by
  intro B
  rw [Matrix.add_mul, trace_add]
  exact add_nonneg (h B) (k B)

theorem RP.smul {T : Doubled ι} {r : ℝ} (h : RP T) (hr : 0 ≤ r) : RP (r • T) := by
  intro B
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
  exact mul_nonneg hr (h B)

theorem RP.sum {q : α → Doubled ι} (h : ∀ i, RP (q i)) : RP (∑ i, q i) := by
  intro B
  rw [Finset.sum_mul, trace_sum]
  exact sum_nonneg fun i _ => h i B

theorem RP.insert {T : Doubled ι} (h : RP T) (A : Matrix ι ι ℝ) : RP (T * (A ⊗ₖ A)) := by
  intro B
  rw [mul_assoc, ← mul_kronecker_mul]
  exact h (A*B)

variable [DecidableEq ι]

theorem rp_one : RP (1 : Doubled ι) := by
  intro B
  rw [one_mul, trace_kronecker]
  exact mul_self_nonneg _

def generator (A : Matrix ι ι ℝ) (r : ℝ) (q : α → Matrix ι ι ℝ) : Doubled ι :=
  A ⊗ₖ 1 + 1 ⊗ₖ A + r • ∑ i, q i ⊗ₖ q i

def euler (A : Matrix ι ι ℝ) (r : ℝ) (q : α → Matrix ι ι ℝ) (u : ℝ) : Doubled ι :=
  (1 + u • A) ⊗ₖ (1 + u • A) + (u*r) • ∑ i, q i ⊗ₖ q i

omit [Fintype ι] in
theorem euler_eq (A : Matrix ι ι ℝ) (r : ℝ) (q : α → Matrix ι ι ℝ) (u : ℝ) :
    euler A r q u = 1 + u • generator A r q + (u*u) • (A ⊗ₖ A) := by
  simp only [euler,generator,add_kronecker,kronecker_add,smul_kronecker,kronecker_smul,
    one_kronecker_one,smul_add,smul_smul]
  abel

theorem euler_limit [Nonempty ι] (A : Matrix ι ι ℝ) (r : ℝ) (q : α → Matrix ι ι ℝ) :
    Tendsto (fun n => euler A r q (dt n)^n) atTop (𝓝 (exp (generator A r q))) := by
  apply product_limit (f := euler A r q)
  · have h := hasDerivAt_id' (0:ℝ)
    rw [funext (euler_eq A r q)]
    have h₁ : HasDerivAt (fun u : ℝ => 1 + u • generator A r q) (generator A r q) 0 := by
      simpa only [one_smul] using! (h.smul_const (generator A r q)).const_add (1 : Doubled ι)
    have h₂ : HasDerivAt (fun u : ℝ => (u*u) • (A ⊗ₖ A)) 0 0 := by
      simpa using! (h.fun_mul h).smul_const (A ⊗ₖ A)
    simpa only [add_zero] using! HasDerivAt.fun_add h₁ h₂
  · simp [euler_eq]

theorem RP.step {T : Doubled ι} {r u : ℝ} (h : RP T)
    (A : Matrix ι ι ℝ) (q : α → Matrix ι ι ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    RP (T * euler A r q u) := by
  rw [euler, Matrix.mul_add, Matrix.mul_smul, Finset.mul_sum]
  exact (h.insert _).add ((RP.sum (fun i => h.insert (q i))).smul (mul_nonneg hu hr))

theorem RP.evolve [Nonempty ι] {T : Doubled ι} {r : ℝ} (h : RP T)
    (A : Matrix ι ι ℝ) (q : α → Matrix ι ι ℝ) (hr : 0 ≤ r) :
    RP (T * exp (generator A r q)) := by
  intro B
  have hc : Continuous (fun W : Doubled ι => (T*W*(B ⊗ₖ B)).trace) :=
    ((continuous_const.mul continuous_id).mul continuous_const).matrix_trace
  apply ge_of_tendsto (hc.continuousAt.tendsto.comp (euler_limit A r q))
  suffices h' : ∀ n k : ℕ, RP (T * euler A r q (dt n)^k) from
    Eventually.of_forall (fun n => h' n n B)
  intro n k
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.step A q hr (by unfold dt; positivity)

end Kron

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
variable (δ : I → X) (t U μ β : ℝ)

def oneColor := (β*t) • (∑ a : Arc X I, transfer (dst δ a) (src δ a)) +
  (β*μ) • ∑ x : X, occ x

theorem generator_eq : generator (oneColor δ t μ β) (β*U) occ = (-β) • H δ t U μ := by
  rw [H, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, neg_mul_neg, neg_mul, neg_mul, neg_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add]
  simp only [oneColor, generator, add_kronecker, kronecker_add, smul_kronecker, kronecker_smul,
    sum_kron, kron_sum, kinetic, double, N, num_up, num_down, hop_up, hop_down,
    ← mul_kronecker_mul, mul_one, one_mul, sum_add_distrib, smul_add]
  abel

theorem RP.heat_mul {T : Op X} (h : RP T) (hU : 0 ≤ U) (hβ : 0 ≤ β) :
    RP (T * heat δ t U μ β) := by
  rw [heat, ← generator_eq]
  exact h.evolve _ _ (mul_nonneg hβ hU)

theorem heat_RP (hU : 0 ≤ U) (hβ : 0 ≤ β) : RP (heat δ t U μ β) := by
  simpa using RP.heat_mul δ t U μ β rp_one hU hβ

theorem G_nonneg (hU : 0 ≤ U) (hβ : 0 ≤ β) (x y : X) : 0 ≤ G δ t U μ β x y := by
  rw [G, avg, pair_tensor]
  exact div_nonneg (heat_RP δ t U μ β hU hβ _) (Z_pos δ t U μ β).le

end AH
