module

public import Pairing.Flux
public import Pairing.Equilibrium
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite-temperature equilibrium response

We differentiate the grand potential twice at zero flux. The current here
is the *real* skew matrix. Multiplication by i to get the physical current
accounts for the sign in the formula for the second derivative.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Matrix.Norms.Operator

namespace AH

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def form (A J : Matrix ι ι ℝ) : ℝ := (duhamel A J A * J).trace

def kubo (A D J : Matrix ι ι ℝ) (β : ℝ) :=
  (β * form ((-β) • A) J + (exp ((-β) • A) * D).trace) / (exp ((-β) • A)).trace

namespace Flux

variable (A D J : Matrix ι ι ℝ) (β : ℝ)

def gen (a : ℝ) := (-β) • field A D J a
def partition (a : ℝ) := (exp (gen A D J β a)).trace.re
def numerator (a : ℝ) := (exp (gen A D J β a) * velocity D J a).trace.re

omit [DecidableEq ι] in
theorem gen_deriv (a : ℝ) :
    HasDerivAt (gen A D J β) ((-β) • velocity D J a) a :=
  (field_deriv A D J a).const_smul (-β)

omit [Fintype ι] [DecidableEq ι] in
theorem gen_zero : gen A D J β 0 = complexify ((-β) • A) := by
  rw [gen, field_zero, complexify_smul]

theorem partition_zero : partition A D J β 0 = (exp ((-β) • A)).trace := by
  rw [partition, gen_zero, ← complexify_exp, complexify_trace, Complex.ofReal_re]

theorem numerator_zero : numerator A D J β 0 = 0 := by
  rw [numerator, gen_zero, velocity_zero, ← complexify_exp, Matrix.mul_smul, trace_smul,
    ← complexify_mul, complexify_trace, smul_eq_mul]
  simp

theorem partition_deriv (a : ℝ) :
    HasDerivAt (partition A D J β) (-β * numerator A D J β a) a := by
  have h := real_deriv (tr_exp_deriv (gen_deriv A D J β a))
  rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul] at h
  exact h

theorem free_deriv (hβ : 0 < β) {a : ℝ} (ha : partition A D J β a ≠ 0) :
    HasDerivAt (fun x => free β (field A D J x))
      (numerator A D J β a / partition A D J β a) a := by
  have h := ((partition_deriv A D J β a).log ha).neg.div_const β
  rw [show -(-β * numerator A D J β a / partition A D J β a) / β =
      numerator A D J β a / partition A D J β a by field_simp] at h
  exact h

theorem current_term :
    (integralOp (gen A D J β 0) ((-β) • velocity D J 0) (gen A D J β 0) *
      velocity D J 0).trace.re = β * form ((-β) • A) J := by
  rw [gen_zero, velocity_zero, integralOp_scale, integralOp_cscale, ← complexify_integral,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← complexify_mul,
    trace_smul, trace_smul, trace_smul, complexify_trace, Complex.real_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc Complex.I, Complex.I_mul_I, Complex.re_ofReal_mul]
  simp [form]

theorem numerator_deriv :
    HasDerivAt (numerator A D J β)
      (β * form ((-β) • A) J + (exp ((-β) • A) * D).trace) 0 := by
  have h := real_deriv (tr_deriv
    ((mat_exp_derivative (gen_deriv A D J β 0)).fun_mul (velocity_deriv D J)))
  rw [trace_add, Complex.add_re, current_term, gen_zero, ← complexify_exp, ← complexify_mul,
    complexify_trace, Complex.ofReal_re] at h
  exact h

variable [Nonempty ι]

theorem curvature (ha : A.IsSymm) (hβ : 0 < β) :
    HasDerivAt (fun x => free β (field A D J x)) 0 0 ∧
    HasDerivAt (deriv fun x => free β (field A D J x)) (kubo A D J β) 0 := by
  have hp : 0 < partition A D J β 0 := by
    rw [partition_zero]
    exact partition_pos (ha.smul (-β))
  constructor
  · simpa only [numerator_zero,zero_div] using free_deriv A D J β hβ hp.ne'
  have hz := partition_deriv A D J β 0
  have h := (numerator_deriv A D J β).div hz hp.ne'
  rw [numerator_zero, zero_mul, sub_zero, sq, mul_div_mul_right _ _ hp.ne', partition_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hz.continuousAt.eventually_ne hp.ne'] with x hx
  exact (free_deriv A D J β hβ hx).deriv

end Flux

theorem scaled_deriv {f : ℝ → ℝ} {r : ℝ} (hf : HasDerivAt f 0 0)
    (h : HasDerivAt (deriv f) r 0) (c : ℝ) (g : ∀ a, DifferentiableAt ℝ f a) :
    HasDerivAt (fun x => f (x / c)) 0 0 ∧
    HasDerivAt (deriv fun x => f (x / c)) (r / c^2) 0 := by
  have e (a : ℝ) := (hasDerivAt_id' a).div_const c
  have d (a : ℝ) : HasDerivAt (fun x => f (x / c)) (deriv f (a / c) * (1 / c)) a :=
    (g (a/c)).hasDerivAt.comp a (e a)
  constructor
  · simpa only [zero_div, hf.deriv, zero_mul] using d 0
  have hh : HasDerivAt (deriv f) r (0 / c) := by rwa [zero_div]
  have hs := (hh.comp 0 (e 0)).mul_const (1 / c)
  rw [show r * (1/c) * (1/c) = r / c^2 by ring] at hs
  apply hs.congr_of_eventuallyEq
  filter_upwards with x
  exact (d x).deriv

theorem response_derivs {A D J : Matrix ι ι ℝ} [Nonempty ι] (ha : A.IsSymm) (hd : D.IsSymm)
    (hj : Jᵀ = -J) {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    HasDerivAt (fun x => free β (field A D J (x / c))) 0 0 ∧
    HasDerivAt (deriv fun x => free β (field A D J (x / c))) (kubo A D J β / c^2) 0 := by
  obtain ⟨h,k⟩ := Flux.curvature A D J β ha hβ
  apply scaled_deriv h k c
  intro a
  have hp := Flux.trace_positive ((Flux.field_hermitian ha hd.eq hj a).smul
    (show IsSelfAdjoint (-β) by simp [IsSelfAdjoint]))
  exact (Flux.free_deriv A D J β hβ hp.1.ne').differentiableAt

end AH
