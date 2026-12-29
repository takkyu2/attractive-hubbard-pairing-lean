module

public import Pairing.Reference
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Comparison in imaginary time

The generator K here is the exponent, with the minus sign included.
We evolve a vector of observables by the one-particle semigroup while
moving the insertion through the thermal trace.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

namespace AH.Walk
open GibbsTrace
variable {ι X : Type} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]

theorem heat_deriv_entry (B : Matrix X X ℝ) (x y : X) (s : ℝ) :
    HasDerivAt (fun t => exp (t • B) x y) ((exp (s • B) * B) x y) s :=
  (Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_exp_smul_const B s)

def evolve (B : Matrix X X ℝ) (K : SqR ι) (f : X → SqR ι) (s : ℝ) (x : X) :=
  actOn (exp (s • B)) (fun y => bridge K (f y) K s) x

def residual (B : Matrix X X ℝ) (K : SqR ι) (f : X → SqR ι) (x : X) :=
  actOn B f x + ad K (f x)

omit [DecidableEq X] in
theorem act_bridge (B : Matrix X X ℝ) (K : SqR ι) (f : X → SqR ι) (s : ℝ) (x : X) :
    actOn B (fun y => bridge K (f y) K s) x = bridge K (actOn B f x) K s := by
  simp only [actOn,bridge,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem evolve_deriv (B : Matrix X X ℝ) (K : SqR ι) (f : X → SqR ι) (s : ℝ) (x : X) :
    HasDerivAt (fun t => evolve B K f t x) (evolve B K (residual B K f) s x) s := by
  have h := HasDerivAt.fun_sum (u := univ) fun y _ =>
    (heat_deriv_entry B x y s).smul (bridge_deriv K (f y) K s)
  simp only [sum_add_distrib] at h
  have he (y : X) : bridge K (residual B K f y) K s =
      actOn B (fun i => bridge K (f i) K s) y + bridge K (ad K (f y)) K s := by
    rw [act_bridge,residual,bridge,Matrix.mul_add,Matrix.add_mul]; rfl
  suffices hr : evolve B K (residual B K f) s x =
      actOn (exp (s • B) * B) (fun i => bridge K (f i) K s) x +
      actOn (exp (s • B)) (fun y => bridge K (ad K (f y)) K s) x by
    rw [hr]
    simpa only [evolve,actOn,ad,add_comm] using! h
  rw [evolve,act_comp]
  simp only [actOn,he,smul_add,sum_add_distrib]

variable [Nonempty ι] [Nonempty X]
variable {B : Matrix X X ℝ} {K : SqR ι} {f : X → SqR ι}

theorem evolve_nn (hb : Metzler B) (hk : Metzler K) (hf : ∀ y, Entries (f y))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (x : X) : Entries (evolve B K f s x) := by
  have he := (hb.smul hs.1).exp_entries
  have hg := (hk.smul hs.1).exp_entries
  have hd := (hk.smul (sub_nonneg.mpr hs.2)).exp_entries
  exact Entries.sum _ fun y _ => ((hg.mul (hf y)).mul hd).smul (he x y)

theorem trace_comparison (hb : Metzler B) (hk : Metzler K)
    (hr : ∀ y, Entries (residual B K f y)) (x : X) {D : SqR ι} (hd : Entries D) :
    (f x * exp K * D).trace ≤ ∑ y, exp B x y * (exp K * f y * D).trace := by
  let F (s : ℝ) := (evolve B K f s x * D).trace
  let F' (s : ℝ) := (evolve B K (residual B K f) s x * D).trace
  have h (s : ℝ) : HasDerivAt F (F' s) s :=
    (traceLinearMap ι ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      ((evolve_deriv B K f s x).mul_const D)
  have hm : MonotoneOn F (Set.Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (continuous_iff_continuousAt.mpr (fun s => (h s).continuousAt)).continuousOn
      (fun s _ => (h s).hasDerivWithinAt)
      (fun s hs => ((evolve_nn hb hk hr (interior_subset hs) x).mul hd).trace)
  have he := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [F,evolve,zero_smul,one_smul,exp_zero,act_one,bridge,sub_self,sub_zero,
    one_mul,mul_one] at he
  simpa only [actOn,Finset.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul] using he

end AH.Walk
