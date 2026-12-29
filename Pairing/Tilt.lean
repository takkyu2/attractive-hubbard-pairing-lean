module

public import Pairing.Gauge
public import Pairing.Bounds
public import Pairing.Shell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # The cost of a spatially varying real gauge on the electron trace -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace
namespace AH

section General
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem gauge_t (v : ι → ℝ) (A : Matrix ι ι ℝ) :
    (gauge v A)ᵀ = gauge (-v) Aᵀ := by
  ext i j
  rw [transpose_apply, gauge_apply, gauge_apply, Pi.neg_apply, Pi.neg_apply, neg_sub_neg,
    transpose_apply]

end General

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
variable (δ : I → X) (t U μ β : ℝ) (v : X → ℝ)

def bond (a : Arc X I) : Op X :=
  hop false (dst δ a) (src δ a) + hop true (dst δ a) (src δ a)
def grad (a : Arc X I) := v (dst δ a) - v (src δ a)
def walk (w : Arc X I → ℝ) : Op X := ∑ a, w a • bond δ a
def Dirichlet := ∑ a, grad δ v a ^ 2
def tiltCost : Op X := walk δ (fun a => Real.cosh (grad δ v a) - 1)

omit [Fintype I] in
theorem bond_t (a : Arc X I) : (bond δ a)ᵀ = bond δ (rev a) := by
  simp only [bond, transpose_add, hop_t, src_rev, dst_rev]

omit [Fintype X] [Fintype I] in
theorem grad_rev (a : Arc X I) : grad δ v (rev a) = -grad δ v a := by
  simp only [grad, dst_rev, src_rev, neg_sub]

theorem walk_symm {w : Arc X I → ℝ} (h : ∀ a, w (rev a) = w a) : (walk δ w).IsSymm := by
  rw [IsSymm, walk, transpose_sum]
  conv_rhs => rw [← sum_rev]
  simp only [transpose_smul,bond_t,h]

theorem cost_symm : (tiltCost δ v).IsSymm := by
  apply walk_symm
  intro a
  rw [grad_rev, Real.cosh_neg]

omit [Fintype I] in
theorem bond_bound (a : Arc X I) : Bound (bond δ a) 2 := by
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact (hop_bound _ _ _).add (hop_bound _ _ _)

theorem cost_bound (hv : ∀ a, |grad δ v a| ≤ 1) :
    Bound (tiltCost δ v) (2 * Dirichlet δ v) := by
  rw [tiltCost, walk, Dirichlet, Finset.mul_sum]
  apply Bound.sum
  intro a _
  have h := (bond_bound δ a).smul (sub_nonneg.mpr (Real.one_le_cosh (grad δ v a)))
  have e : (Real.cosh (grad δ v a) - 1) * 2 ≤ 2 * grad δ v a ^ 2 := by
    linarith [Planar.cosh_loss (hv a)]
  exact ⟨fun i => (h.1 i).trans e, fun j => (h.2 j).trans e⟩

omit [Fintype I] in
theorem gauge_bond (a : Arc X I) :
    gauge (potential v) (bond δ a) = Real.exp (grad δ v a) • bond δ a :=
  ((shift_hop v false _ _).add (shift_hop v true _ _)).gauge_eq

theorem walk_add (w u : Arc X I → ℝ) : walk δ w + walk δ u = walk δ (fun a => w a + u a) := by
  simp only [walk, add_smul, sum_add_distrib]

theorem walk_smul (w : Arc X I → ℝ) (r : ℝ) :
    r • walk δ w = walk δ (fun a => r * w a) := by
  simp only [walk, Finset.smul_sum, smul_smul]

theorem walk_transpose (w : Arc X I → ℝ) :
    (walk δ w)ᵀ = walk δ (fun a => w (rev a)) := by
  rw [walk, transpose_sum, walk]
  conv_rhs => rw [← sum_rev]
  simp only [transpose_smul, bond_t, rev_rev]

theorem gauge_kinetic :
    gauge (potential v) (kinetic δ) = walk δ (fun a => Real.exp (grad δ v a)) := by
  change gauge (potential v) (∑ a, bond δ a) = _
  simp only [gauge_sum, gauge_bond, walk]

theorem symm_kinetic :
    symmPart (gauge (potential v) (kinetic δ)) = kinetic δ + tiltCost δ v := by
  have e : kinetic δ = walk δ (fun _ => 1) := by simp only [walk, one_smul, bond, kinetic]
  rw [gauge_kinetic, symmPart, walk_transpose, walk_smul, walk_smul, walk_add, e, tiltCost,
    walk_add]
  apply congrArg (walk δ)
  funext a
  rw [grad_rev, Real.cosh_eq]
  ring

theorem symm_gauge :
    symmPart (gauge (potential v) ((-β) • H δ t U μ)) =
      (-β) • H δ t U μ + (β*t) • tiltCost δ v := by
  have h := congrArg (fun M : Op X => (β*t) • M) (symm_kinetic δ v)
  simp only [symmPart, smul_add, smul_smul] at h
  simp only [H, gauge_scale, gauge_sub, gauge_double, gauge_N, symmPart, transpose_smul,
    transpose_sub, (N_symm X).eq, (double_symm X).eq, smul_sub, smul_smul,
    neg_mul, mul_neg, neg_neg]
  rw [show (1/2:ℝ) * (β*t) = β*t*(1/2) by ring]
  trans ((β*t) • kinetic δ + (β*t) • tiltCost δ v) + (β*U) • double X + (β*μ) • N X
  · rw [← h]
    module
  module

theorem tilted_trace (ht : 0 ≤ t) (hβ : 0 ≤ β) (hv : ∀ a, |grad δ v a| ≤ 1) :
    (exp (symmPart (gauge (potential v) ((-β) • H δ t U μ)))).trace ≤
      Real.exp (β*t*(2 * Dirichlet δ v)) * Z δ t U μ β := by
  rw [symm_gauge]
  exact pressure_cost ((H_symm δ t U μ).smul (-β)) ((cost_symm δ v).smul _)
    ((cost_bound δ v hv).smul (mul_nonneg hβ ht))

theorem gauge_upper (ht : 0 ≤ t) (hβ : 0 ≤ β) (hv : ∀ a, |grad δ v a| ≤ 1) (x y : X) :
    G δ t U μ β x y ≤ Real.exp (2*(v x-v y) + β*t*(2 * Dirichlet δ v)) := by
  rw [G, avg, div_le_iff₀ (Z_pos _ _ _ _ _), heat, (shift_pair v x y).exp_insert,
    Real.exp_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (insertion (pair_bound x y) zero_le_one _).trans ?_
  rw [one_mul]
  exact tilted_trace δ t U μ β v ht hβ hv

end AH
