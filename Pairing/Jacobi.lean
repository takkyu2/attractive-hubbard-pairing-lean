module

public import Pairing.TimeMatrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Jacobi's formula, including the singular case -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick
open GibbsTrace

variable {ι κ ξ : Type}

def Velocity (A : ℝ → Matrix ι κ ℝ) (B : Matrix ι κ ℝ) :=
  ∀ i j, HasDerivAt (fun s => A s i j) (B i j) 0

namespace Velocity

theorem const (A : Matrix ι κ ℝ) : Velocity (fun _ => A) 0 := fun _ _ => hasDerivAt_const ..

theorem add {A C : ℝ → Matrix ι κ ℝ} {B D : Matrix ι κ ℝ}
    (ha : Velocity A B) (hc : Velocity C D) :
    Velocity (fun s => A s + C s) (B+D) := fun i j => (ha i j).add (hc i j)

theorem sub {A C : ℝ → Matrix ι κ ℝ} {B D : Matrix ι κ ℝ}
    (ha : Velocity A B) (hc : Velocity C D) :
    Velocity (fun s => A s - C s) (B-D) := fun i j => (ha i j).sub (hc i j)

theorem mul [Fintype κ] {A : ℝ → Matrix ι κ ℝ} {C : ℝ → Matrix κ ξ ℝ}
    {B : Matrix ι κ ℝ} {D : Matrix κ ξ ℝ} (ha : Velocity A B) (hc : Velocity C D) :
    Velocity (fun s => A s * C s) (B*C 0+A 0*D) := by
  intro i j
  have he := HasDerivAt.fun_sum (u := univ) (fun k _ => (ha i k).fun_mul (hc k j))
  simpa only [Matrix.add_apply,Matrix.mul_apply,sum_add_distrib,add_comm] using! he

variable [Fintype ι] [DecidableEq ι] {A : ℝ → SqR ι} {B : SqR ι}

theorem det (ha : Velocity A B) :
    HasDerivAt (fun s => (A s).det) ((A 0).adjugate * B).trace 0 := by
  let sgn (σ : Equiv.Perm ι) : ℝ := ↑(↑(Equiv.Perm.sign σ) : ℤ)
  have he := HasDerivAt.fun_sum (u := univ) (fun σ : Equiv.Perm ι => fun _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => ha (σ i) i)).const_mul (sgn σ))
  simp_rw [Matrix.det_apply']
  convert he using 1
  simp only [trace,diag_apply,Finset.mul_sum,smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hr : ((A 0).adjugate * B) i i = ((A 0).updateCol i (B.col i)).det := by
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec]
    rfl
  rw [hr,Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ i),updateCol_self,col_apply,mul_comm (B _ _)]
  congr 2
  exact prod_congr rfl fun j hj => Matrix.updateCol_ne (mem_erase.mp hj).1

theorem jacobi (ha : Velocity A B) (hz : (A 0).det ≠ 0) :
    HasDerivAt (fun s => (A s).det) ((A 0).det * ((A 0)⁻¹*B).trace) 0 := by
  have he : (A 0).det • (A 0)⁻¹ = (A 0).adjugate := by
    rw [← Matrix.mul_one ((A 0).adjugate),← Matrix.mul_nonsing_inv (A 0) (isUnit_iff_ne_zero.mpr hz),
      ← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,one_mul]
  simpa only [← he,Matrix.smul_mul,trace_smul,smul_eq_mul] using ha.det

theorem inverse (ha : Velocity A B) (hz : (A 0).det ≠ 0) :
    Velocity (fun s => (A s)⁻¹) (-((A 0)⁻¹ * B * (A 0)⁻¹)) := by
  have ht (i j : ι) : DifferentiableAt ℝ (fun s => (A s)⁻¹ i j) 0 := by
    have hh : Velocity (fun s => (A s).updateRow j (Pi.single i 1)) (B.updateRow j 0) := by
      intro x y
      by_cases h : x = j
      · simp only [Matrix.updateRow_apply,ite_eq_left h,Pi.zero_apply]
        exact hasDerivAt_const ..
      simpa only [Matrix.updateRow_apply,ite_eq_right h] using ha x y
    simpa only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,adjugate_apply]
      using! (ha.det.differentiableAt.inv hz).mul hh.det.differentiableAt
  let D := Matrix.of fun i j => deriv (fun s => (A s)⁻¹ i j) 0
  have hd : Velocity (fun s => (A s)⁻¹) D := fun i j => (ht i j).hasDerivAt
  have h₀ : D * A 0 + (A 0)⁻¹ * B = 0 := by
    ext i j
    have he : (fun s => ((A s)⁻¹ * A s) i j) =ᶠ[𝓝 (0:ℝ)] (fun _ => (1 : SqR ι) i j) := by
      filter_upwards [ha.det.continuousAt.eventually_ne hz] with s hs
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs)]
    exact ((hd.mul ha i j).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const ..)
  have h₁ := congrArg (· * (A 0)⁻¹) (eq_neg_of_add_eq_zero_left h₀)
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz),mul_one,neg_mul] at h₁
  rw [← h₁]; exact hd

end Velocity
end AH.Wick
