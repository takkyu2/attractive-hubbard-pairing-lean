module

public import Pairing.WalkSpectrum
public import Pairing.Atomic
public import Pairing.Gaussian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.GCongr

/-!
# Uniform pressure estimate for the entropy comparison

Use the fugacity variable only in the reference ensemble. It ranges
between 1 and the auxiliary time τ. No thermodynamic limit occurs.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
namespace AH.Walk
open GibbsTrace Spectral

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)

def logZ (τ z : ℝ) := Real.log (total (refHam δ τ z τ) 1)

theorem logZ_deriv (τ z : ℝ) :
    HasDerivAt (logZ δ τ) (-ev (refHam δ τ z τ) 1 (double X)) z := by
  let S (y : ℝ) := (-1:ℝ) • refHam δ τ y τ
  have he : HasDerivAt S (-(double X)) z := by
    have e : S = fun y => S 0 + y • (-double X) := by
      funext y
      unfold S refHam rate
      module
    rw [e]
    simpa only [one_smul] using! ((hasDerivAt_id' z).smul_const (-double X)).const_add (S 0)
  have h := (pressure_deriv he).log (show (exp (S z)).trace ≠ 0 from
    (total_pos (ref_symm δ τ z τ).eq 1).ne')
  rw [mul_neg,trace_neg,neg_div] at h
  rw [ev_eq]
  exact h

variable {δ} {L : ℕ} [NeZero L] (g : Grid δ L)

include g in
theorem interpolate {τ : ℝ} (ht : 1 ≤ τ) :
    logZ δ τ 1 ≤ Fintype.card X * (3 * Real.exp (-τ)) +
      2 * (∑ k : Torus I L, Real.exp (-τ * dispersion k)) := by
  let P := ∑ k : Torus I L, Real.exp (-τ * dispersion k)
  let f (z : ℝ) := logZ δ τ z - Real.exp (-z) * (2 * P)
  let df (z : ℝ) := -ev (refHam δ τ z τ) 1 (double X) + Real.exp (-z) * (2 * P)
  have hd (z : ℝ) : HasDerivAt f (df z) z := by
    have h := (logZ_deriv δ τ z).sub (((hasDerivAt_id' z).neg.exp).mul_const (2*P))
    simpa only [f,df,Pi.sub_def,mul_neg,mul_one,neg_mul,sub_neg_eq_add] using! h
  have hp (z : ℝ) (hz : 1 ≤ z) : 0 ≤ df z := by
    have h := pair_trace δ z τ (by linarith : 0 ≤ τ) hz
    rw [heat_trace g] at h
    unfold df P
    linarith only [h]
  have hm : MonotoneOn f (Set.Icc 1 τ) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)).continuousOn
      (fun z _ => (hd z).hasDerivWithinAt)
      (fun z hz => hp z (interior_subset hz : z ∈ Set.Icc 1 τ).1)
  have he := hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have h0 : 0 ≤ P := sum_nonneg fun _ _ => (Real.exp_pos _).le
  have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have ha : logZ δ τ τ ≤ _ := (ref_ge_atom δ (by linarith : 0 ≤ τ)).trans (atom_log X τ)
  change logZ δ τ 1 ≤ _ + 2*P
  unfold f at he
  linarith only [he,ha,mul_nonneg (Real.exp_pos (-τ)).le h0,mul_le_mul_of_nonneg_right h1 h0]

include g in
theorem reference_log {τ : ℝ} (ht : 1 ≤ τ) (hw : Real.sqrt τ ≤ L)
    (hd : Fintype.card I = 2 ∨ Fintype.card I = 3) :
    logZ δ τ 1 ≤ 1027 * Fintype.card X / τ := by
  have hp : 0 < τ := zero_lt_one.trans_le ht
  have hu : 1 ≤ Real.sqrt τ := Real.one_le_sqrt.mpr ht
  have he := gaussian I (Real.sqrt_pos.mpr hp) hw
  rw [Real.sq_sqrt hp.le] at he
  have hV : Fintype.card X = L^Fintype.card I :=
    (Fintype.card_congr g.lay.toEquiv).symm.trans (torus_card _ _)
  have hG : (8 * (L:ℝ) / Real.sqrt τ)^Fintype.card I ≤ 512*Fintype.card X/τ := by
    rw [hV,Nat.cast_pow]
    have hL : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
    rcases hd with h|h
    · rw [h,div_pow,Real.sq_sqrt hp.le]
      gcongr
      nlinarith [sq_nonneg (L:ℝ)]
    · rw [h,div_pow,pow_succ (Real.sqrt _),Real.sq_sqrt hp.le]
      field_simp
      linarith
  have hE : Real.exp (-τ) ≤ 1/τ := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le hp (by linarith only [Real.add_one_le_exp τ])
  apply (interpolate g ht).trans
  have h := he.trans hG
  have h' := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (α := ℝ) (Fintype.card X))
  rw [← mul_div_assoc,mul_one] at h'
  rw [mul_div_assoc] at h ⊢
  linarith only [h,h']

end AH.Walk
