module

public import Pairing.DyadSwap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite layer estimate from exponential tails to one exponential moment -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
open Stopping

theorem sum_exp_nat (n : ℕ) : ∑ k ∈ range n, Real.exp (-(k:ℝ)) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,neg_add,Real.exp_add,Nat.cast_zero,neg_zero,
      Real.exp_zero,← sum_mul,Real.exp_neg 1]
    have he := Real.add_one_le_exp 1
    have hh : (∑ k ∈ range n, Real.exp (-(k:ℝ))) * (Real.exp 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
      exact ih.trans (by linarith)
    linarith only [hh]

theorem layer_mean (hr : ∀ j, 0 ≤ r j) (hu : ∀ b, 0 ≤ u b)
    {F : Word B I → ℝ} (hF : ∀ w, 0 ≤ F w) (hK : 0 ≤ K)
    (h : ∀ k : ℕ, restricted r u (fun w => (k:ℝ) ≤ F w) ≤ K * Real.exp (-(2*k))) :
    mean r u (fun w => Real.exp (F w)) ≤ K * Real.exp 1 * 2 := by
  let N := univ.sup (fun w => ⌊F w⌋₊) + 1
  let G (w : Word B I) (k : ℕ) :=
    (if (k:ℝ) ≤ F w then law r u w else 0) * Real.exp ((k:ℝ)+1)
  have h₀ (w) (k) : 0 ≤ G w k := mul_nonneg
    (by split; exact law_nn hr hu _; exact le_rfl) (Real.exp_pos _).le
  have h₁ (w) : law r u w * Real.exp (F w) ≤ ∑ k ∈ range N, G w k := by
    have hN : ⌊F w⌋₊ ∈ range N := mem_range.mpr
      (Nat.lt_succ_of_le (le_sup (f := fun v => ⌊F v⌋₊) (mem_univ w)))
    refine le_trans ?_ (single_le_sum (fun k _ => h₀ w k) hN)
    unfold G
    rw [ite_eq_left (Nat.floor_le (hF w))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Nat.lt_floor_add_one _).le) (law_nn hr hu _)
  apply (sum_le_sum (s := univ) fun w _ => h₁ w).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_exp_nat N) (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  unfold G
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (h k) (Real.exp_pos _).le).trans_eq (by
    rw [mul_assoc,mul_assoc K,← Real.exp_add,← Real.exp_add]; congr 2; ring)

end AH.Census.Group.Heat.Motion
