module

public import Pairing.LogSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # A real interpolation identity for the variation of a determinant -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick.Flux
open GibbsTrace

variable {ι κ σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

variable {A D : SqR ι} {x : ℝ}

def observe (A D : SqR ι) := (A⁻¹ * D).trace

theorem marginal (h : (along A x).det ≠ 0) :
    HasDerivAt (fun t => t * observe (along A t) D)
      ((along A x)⁻¹ * D * (along A x)⁻¹).trace x := by
  let P := along A x
  let Z := P⁻¹
  have ha : Velocity (fun s => along A (x+s)) A := by
    intro i j
    simp only [along,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add x).mul_const (A i j)).const_add
      ((1 : SqR ι) i j)
  have hz := (ha.inverse (by simpa using h)).mul (Velocity.const D)
  simp only [Matrix.mul_zero,add_zero,neg_mul] at hz
  have hh := HasDerivAt.fun_sum (u := univ) (fun j _ => hz j j)
  have hd : HasDerivAt (fun t => observe (along A t) D) (-(Z*A*Z*D)).trace x := by
    apply unshift
    simpa only [observe,Matrix.trace,Matrix.diag_apply,Z,P,add_zero] using! hh
  have hw := (hasDerivAt_id' x).mul hd
  have h₁ : Z + x • (Z * A) = 1 := by
    simpa only [Z,P,along,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] using
      Matrix.nonsing_inv_mul (along A x) (isUnit_iff_ne_zero.mpr h)
  have he : (Z*D*Z).trace = (Z*D - x • (Z*A*Z*D)).trace := by
    rw [trace_mul_cycle]
    apply congrArg Matrix.trace
    apply eq_sub_iff_add_eq.mpr
    have hf := congrArg (fun B : SqR ι => B * Z * D) h₁
    simpa only [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul] using hf
  rw [trace_sub,trace_smul,smul_eq_mul,sub_eq_add_neg,← mul_neg,← trace_neg] at he
  change HasDerivAt _ (Z*D*Z).trace x
  rw [he]
  simpa only [observe,Z,P,one_mul] using! hw

theorem mean (A D : SqR ι)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, (along A t).det ≠ 0) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, observe (1+A) D = ((along A t)⁻¹*D*(along A t)⁻¹).trace := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope
    (fun t => t * observe (along A t) D) (fun t => ((along A t)⁻¹*D*(along A t)⁻¹).trace)
    zero_lt_one (fun t ht => (marginal (D := D) (h t ht)).continuousAt.continuousWithinAt)
    (fun t ht => marginal (h t (Set.Ioo_subset_Icc_self ht)))
  exact ⟨t,ht,by simpa [along] using he.symm⟩

end AH.Wick.Flux
