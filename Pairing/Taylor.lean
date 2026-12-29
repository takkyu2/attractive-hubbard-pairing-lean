module

public import Pairing.Extensive
public import Pairing.PairProjection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar Taylor inequalities for orthogonal conjugation -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
namespace AH.Rotation
open GibbsTrace
section Scalar

variable {f g h k : ℝ → ℝ} {r x : ℝ}

theorem integrate_le (hf : ∀ s, HasDerivAt f (g s) s) (hh : ∀ s, HasDerivAt h (k s) s)
    (h0 : f 0 ≤ h 0) (he : ∀ s, 0 ≤ s → g s ≤ k s) (hx : 0 ≤ x) : f x ≤ h x := by
  have hd (s : ℝ) := (hh s).sub (hf s)
  have hm : MonotoneOn (h-f) (Set.Icc 0 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (continuous_iff_continuousAt.mpr (fun s => (hd s).continuousAt)).continuousOn
      (fun s _ => (hd s).hasDerivWithinAt)
      (fun s hs => sub_nonneg.mpr (he s (interior_subset hs : s ∈ Set.Icc 0 x).1))
  exact sub_nonneg.mp ((sub_nonneg.mpr h0).trans
    (hm (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx))

theorem first (hf : ∀ s, HasDerivAt f (g s) s) (he : ∀ s, g s ≤ r)
    (hx : 0 ≤ x) : f x ≤ f 0 + r*x := by
  apply integrate_le (h := fun s => f 0 + r*s) hf (k := fun _ => r) _ (by simp) (fun s _ => he s) hx
  intro s
  simpa only [mul_one] using! ((hasDerivAt_id' s).const_mul r).const_add (f 0)

theorem second (hf : ∀ s, HasDerivAt f (g s) s) (hg : ∀ s, HasDerivAt g (h s) s)
    (he : ∀ s, h s ≤ r) (hx : 0 ≤ x) : f x ≤ f 0 + g 0*x + r/2*x^2 := by
  apply integrate_le (h := fun s => f 0 + g 0*s + r/2*s^2) hf
    (k := fun s => g 0 + r*s) _ (by simp) (fun _ hs => first hg he hs) hx
  intro s
  have h1 := ((hasDerivAt_id' s).const_mul (g 0)).const_add (f 0)
  have h2 := ((hasDerivAt_id' s).pow 2).const_mul (r/2)
  convert h1.add h2 using 1
  norm_num
  ring

theorem third (hf : ∀ s, HasDerivAt f (g s) s) (hg : ∀ s, HasDerivAt g (h s) s)
    (hh : ∀ s, HasDerivAt h (k s) s) (he : ∀ s, k s ≤ r) (hx : 0 ≤ x) :
    f x ≤ f 0 + g 0*x + h 0/2*x^2 + r/6*x^3 := by
  apply integrate_le (h := fun s => f 0 + g 0*s + h 0/2*s^2 + r/6*s^3) hf
    (k := fun s => g 0 + h 0*s + r/2*s^2) _ (by simp) (fun _ hs => second hg hh he hs) hx
  intro s
  have h1 := ((hasDerivAt_id' s).const_mul (g 0)).const_add (f 0)
  have h2 := ((hasDerivAt_id' s).pow 2).const_mul (h 0/2)
  have h3 := ((hasDerivAt_id' s).pow 3).const_mul (r/6)
  convert (h1.add h2).add h3 using 1
  norm_num
  ring

end Scalar

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)
  (v : Ket X) (B : Op X)

def turn (s : ℝ) := exp (s • generator δ) * v
def obs (s : ℝ) := bracket (turn δ v s) B

theorem turn_zero : turn δ v 0 = v := by simp [turn]
theorem obs_zero : obs δ v B 0 = bracket v B := by rw [obs,turn_zero]

theorem turn_t (s : ℝ) :
    (exp (s • generator δ))ᵀ = exp (s • (-generator δ)) := by
  rw [← Matrix.exp_transpose,transpose_smul,generator_t]

theorem turn_mass (s : ℝ) : mass (turn δ v s) = mass v := by
  rw [turn,mass_mul,turn_t,smul_neg,← Matrix.exp_add_of_commute _ _
    (Commute.refl (s • generator δ)).neg_left,neg_add_cancel,exp_zero,bracket_one]

theorem obs_eq (s : ℝ) :
    obs δ v B s = (exp (s • (-generator δ)) * B * exp (s • generator δ) * (v*vᵀ)).trace := by
  rw [obs,turn,bracket,transpose_mul,turn_t]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm vᵀ]
  simp only [Matrix.mul_assoc]

theorem obs_deriv (s : ℝ) : HasDerivAt (obs δ v B) (obs δ v (ad B (generator δ)) s) s := by
  have e := ((hasDerivAt_exp_smul_const (-generator δ) s).mul_const B).fun_mul
    (hasDerivAt_exp_smul_const' (generator δ) s)
  have h := (traceLinearMap (Fock X) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
    (e.mul_const (v*vᵀ))
  rw [show obs δ v B = _ from funext (obs_eq δ v B),obs_eq]
  simpa only [ad,Function.comp_def,sub_eq_add_neg,mul_neg,neg_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_assoc,add_comm] using! h

theorem obs_bound {A : Op X} {r : ℝ} (h : Bound A r) (s : ℝ) :
    obs δ v A s ≤ r * mass v := by
  simpa only [turn_mass,obs] using bracket_bound (turn δ v s) h

end AH.Rotation
