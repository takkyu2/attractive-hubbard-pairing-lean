module

public import Pairing.Continuum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The static Duhamel bilinear form and a cold-uniform integral -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace intervalIntegral
open scoped Matrix.Norms.Operator
namespace AH.Wire
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] (K A B C : SqR ι)

def sus := (duhamel K A K * B).trace

theorem sus_repr : sus K A B = ∫ u in (0:ℝ)..1, (bridge K A K u * B).trace := by
  let L : SqR ι →ₗ[ℝ] ℝ :=
    { toFun := fun D => (D*B).trace
      map_add' := fun D E => by rw [Matrix.add_mul,trace_add]
      map_smul' := fun c D => by rw [Matrix.smul_mul,trace_smul]; rfl }
  exact (L.toContinuousLinearMap.intervalIntegral_comp_comm
    ((bridge_cont K A K).intervalIntegrable (0:ℝ) 1 (μ := MeasureTheory.volume))).symm

theorem sus_swap : sus K A B = sus K B A := by
  rw [sus_repr,sus_repr,← show (∫ u in (0:ℝ)..1, (bridge K B K (1-u) * A).trace) =
    ∫ u in (0:ℝ)..1, (bridge K B K u * A).trace by
      simpa only [sub_self,sub_zero] using integral_comp_sub_left (a := (0:ℝ)) (b := 1)
        (fun u => (bridge K B K u * A).trace) 1]
  apply integral_congr
  intro u _
  change (bridge K A K u * B).trace = (bridge K B K (1-u) * A).trace
  rw [bridge,bridge,sub_sub_cancel,mul_assoc _ (exp _) B,mul_assoc _ (exp _) A,trace_mul_comm]

theorem sus_sub : sus K A (B-C) = sus K A B - sus K A C := by
  rw [sus,sus,sus,Matrix.mul_sub,trace_sub]

theorem sus_add : sus K A (B+C) = sus K A B + sus K A C := by
  rw [sus,sus,sus,Matrix.mul_add,trace_add]

theorem sus_smul (r : ℝ) : sus K A (r • B) = r * sus K A B := by
  rw [sus,sus,Matrix.mul_smul,trace_smul,smul_eq_mul]

theorem sus_sum {α : Type} (S : Finset α) (f : α → SqR ι) :
    sus K A (∑ a ∈ S, f a) = ∑ a ∈ S, sus K A (f a) := by
  simp only [sus,Finset.mul_sum,trace_sum]

theorem sus_sub' : sus K (A-B) C = sus K A C - sus K B C := by
  rw [sus_swap,sus_sub,sus_swap K C A,sus_swap K C B]

theorem sus_smul' (r : ℝ) : sus K (r • A) B = r * sus K A B := by
  rw [sus_swap,sus_smul,sus_swap K B]

theorem sus_sum' {α : Type} (S : Finset α) (f : α → SqR ι) :
    sus K (∑ a ∈ S, f a) B = ∑ a ∈ S, sus K (f a) B := by
  rw [sus_swap,sus_sum]
  exact sum_congr rfl fun a _ => sus_swap ..

theorem sus_derivative : sus K (ad K A) B = (exp K * ad A B).trace := by
  rw [sus,ad,duhamel_eval,ad,Matrix.sub_mul,trace_sub,Matrix.mul_sub,trace_sub,
    mul_assoc (exp K),mul_assoc A,trace_mul_comm A,mul_assoc (exp K)]

theorem exp_int_bound {a : ℝ} (ha : 0 < a) :
    (∫ u in (0:ℝ)..1, Real.exp (-a*u)) ≤ 1/a := by
  have hd (u : ℝ) : HasDerivAt (fun v => Real.exp (-a*v)/(-a)) (Real.exp (-a*u)) u := by
    convert (((hasDerivAt_id' u).const_mul (-a)).exp.div_const (-a)) using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((show Continuous (fun u => Real.exp (-a*u)) by fun_prop).intervalIntegrable _ _)]
  rw [mul_zero,Real.exp_zero,mul_one]
  field_simp
  linarith only [Real.exp_pos (-a)]

theorem sus_decay {z a : ℝ} (hz : 0 ≤ z) (ha : 0 < a)
    (h : ∀ u ∈ Set.Icc (0:ℝ) 1, |(bridge K A K u * B).trace| ≤
      z * Real.exp (-a * min u (1-u))) : |sus K A B| ≤ z * (2/a) := by
  let f (u : ℝ) := Real.exp (-a * u)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous (fun u : ℝ => f (1-u)) := hf.comp (continuous_const.sub continuous_id')
  have hi := hf.intervalIntegrable (0:ℝ) 1 (μ := MeasureTheory.volume)
  have hj := hg.intervalIntegrable (0:ℝ) 1 (μ := MeasureTheory.volume)
  have hc : Continuous (fun u => (bridge K A K u * B).trace) :=
    ((bridge_cont K A K).mul continuous_const).matrix_trace
  rw [sus_repr,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm zero_le_one).trans
  apply (integral_mono_on zero_le_one (hc.norm.intervalIntegrable _ _)
    ((hi.add hj).const_mul z) ?_).trans
  · rw [intervalIntegral.integral_const_mul,integral_add hi hj,integral_comp_sub_left,
      sub_self,sub_zero]
    apply mul_le_mul_of_nonneg_left _ hz
    have he : (∫ u in (0:ℝ)..1, f u) ≤ 1/a := exp_int_bound ha
    exact (add_le_add he he).trans_eq (by ring)
  intro u hu
  rw [Real.norm_eq_abs]
  apply (h u hu).trans
  apply mul_le_mul_of_nonneg_left _ hz
  rcases le_total u (1-u) with e|e
  · rw [min_eq_left e]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [min_eq_right e]; exact le_add_of_nonneg_left (Real.exp_pos _).le

end AH.Wire
