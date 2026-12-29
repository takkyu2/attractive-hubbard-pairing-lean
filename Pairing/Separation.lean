module

public import Pairing.Corrections
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Convergence of the full matrix exponential to the slow subspace -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Matrix.Norms.Operator
namespace AH.Slow
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D P E B : SqR ι}
  (s : Split D P E) (h : P*B*P = 0) (C : SqR ι)

def reference (D P E B C : SqR ι) :=
  generator D (cleared P B) (cleared P (correction P E B C))

include s h in
theorem slow_eq (u : ℝ) :
    reference D P E B C u * P = P * effective P E B C := by
  have he := retained s h C
  rw [reference,generator,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    s.dp,clear_right s.pp,h,smul_zero,smul_zero,zero_add,sub_zero,he]
  rw [effective,← mul_assoc,← mul_assoc,s.pp]

include s in
theorem fast_eq (u : ℝ) :
    reference D P E B C u * (1-P) = (1-P) * reference (D+P) P E B C u := by
  have hr (T : SqR ι) : cleared P T * (1-P) = (1-P) * cleared P T := by
    rw [mul_sub,sub_mul,mul_one,one_mul,clear_left s.pp,clear_right s.pp]
  have hd : D * (1-P) = (1-P) * (D+P) := by
    rw [mul_sub,mul_one,s.dp,sub_zero,sub_mul,one_mul,mul_add,s.pd,s.pp,zero_add,add_sub_cancel_right]
  rw [reference,reference,generator,generator,Matrix.mul_sub (1-P),Matrix.sub_mul _ _ (1-P),
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,hr,hr,hd]

include s h in
theorem split_exp (u t : ℝ) :
    exp (t • reference D P E B C u) =
    P * exp (t • effective P E B C) + (1-P) * exp (t • reference (D+P) P E B C u) := by
  rw [← intertwining (slow_eq s h C u),← intertwining (fast_eq (B := B) s C u),← mul_add,
    add_sub_cancel, mul_one]

variable [Nonempty ι] (hd : PositiveDiagonal (D+P))
include s h hd

theorem reference_limit :
    Tendsto (fun u => exp (reference D P E B C u)) (𝓝[>] 0) (𝓝 (P*exp (effective P E B C))) ∧
      ∃ K, ∀ᶠ u : ℝ in 𝓝[>] 0, Uniform (reference D P E B C u) K := by
  obtain ⟨he,hh⟩ := extinct (cleared P B) (cleared P (correction P E B C)) hd
  constructor
  · have hg := ((he.const_mul (1-P)).const_add (P*exp (effective P E B C)))
    rw [mul_zero,add_zero] at hg
    refine hg.congr fun u => ?_
    simpa only [one_smul] using! (split_exp s h C u 1).symm
  obtain ⟨M,hM⟩ := compact_bound (effective P E B C)
  refine ⟨‖P‖*M+‖1-P‖*1,?_⟩
  filter_upwards [hh] with u hu t ht
  rw [split_exp s h]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _)))
    ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hu t ht) (norm_nonneg _))))

theorem separation :
    Tendsto (fun u => exp (generator D B C u)) (𝓝[>] 0) (𝓝 (P*exp (effective P E B C))) := by
  obtain ⟨ht,K,hk⟩ := reference_limit s h C hd
  exact exponential_limit D B C _ _ (corrector P E B)
    (corrector P E (correction P E B C)) (adjust s B) (adjust s (correction P E B C)) hk ht

end AH.Slow
