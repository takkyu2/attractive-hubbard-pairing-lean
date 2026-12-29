module

public import Pairing.Damping
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

/-! # Error control by an approximate intertwiner near the identity -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace intervalIntegral
open scoped Matrix.Norms.Operator
namespace AH.Slow
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B : SqR ι} {M C : ℝ}

def Uniform (A : SqR ι) (C : ℝ) :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ‖exp (s • A)‖ ≤ C

theorem Uniform.nn (h : Uniform A M) : 0 ≤ M :=
  (norm_nonneg _).trans (h 0 ⟨le_rfl,zero_le_one⟩)

theorem compact_bound (A : SqR ι) : ∃ C, Uniform A C := by
  have h : Continuous (fun s : ℝ => ‖exp (s • A)‖) := by fun_prop
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) h.continuousOn
  exact ⟨_,fun _ hs => hx hs⟩

theorem error_bound (ha : Uniform A M) (hb : Uniform B C)
    (Y : SqR ι) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖exp (s • A) * Y - Y * exp (s • B)‖ ≤ M * ‖A * Y - Y * B‖ * C := by
  let F := bridge (s • A) Y (s • B)
  have h (t : ℝ) := bridge_deriv (s • A) Y (s • B) t
  have hd (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
      ‖bridge (s • A) ((s • A) * Y - Y * (s • B)) (s • B) t‖ ≤ M * ‖A*Y-Y*B‖ * C := by
    rw [Matrix.smul_mul,Matrix.mul_smul,← smul_sub,bridge,smul_smul,smul_smul]
    have hv : ‖s • (A*Y-Y*B)‖ ≤ ‖A*Y-Y*B‖ := by
      rw [norm_smul,Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have hi : t * s ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg ht.1 hs.1,
      (mul_le_of_le_one_left hs.1 ht.2.le).trans hs.2⟩
    have hj : (1-t)*s ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg (sub_nonneg.mpr ht.2.le) hs.1,
      (mul_le_of_le_one_left hs.1 (sub_le_self 1 ht.1)).trans hs.2⟩
    exact (norm_mul_le ..).trans (mul_le_mul
      ((norm_mul_le ..).trans (mul_le_mul (ha _ hi) hv (norm_nonneg _) ha.nn))
      (hb _ hj) (norm_nonneg _) (mul_nonneg ha.nn (norm_nonneg _)))
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (f := F)
    (fun t _ => (h t).hasDerivWithinAt) hd 1 ⟨zero_le_one,le_rfl⟩
  simpa only [F,bridge,sub_self,sub_zero,zero_smul,one_smul,exp_zero,one_mul,mul_one] using! he

def defect (A B Y : SqR ι) (C : ℝ) :=
  ‖1-Y‖ + C * ‖A*Y-Y*B‖

theorem shift_bound (ha : Uniform A M) (hb : Uniform B C)
    (Y : SqR ι) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖exp (s • A) - exp (s • B)‖ ≤ (M+C) * defect A B Y C := by
  have he := error_bound ha hb Y hs
  let U := exp (s • A)
  let V := exp (s • B)
  rw [show U - V = (U*Y-Y*V) + (U*(1-Y) - (1-Y)*V) by
    rw [mul_sub,sub_mul,mul_one,one_mul]; abel]
  refine (norm_add_le ..).trans ((add_le_add he ((norm_sub_le ..).trans
    (add_le_add ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (ha _ hs) (norm_nonneg _)))
      ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hb _ hs) (norm_nonneg _)))))).trans ?_)
  unfold defect
  linarith only [mul_nonneg (sq_nonneg C) (norm_nonneg (A*Y-Y*B))]

theorem transfer_bound (hb : Uniform B C)
    (Y : SqR ι) (he : defect A B Y C ≤ 1/2) :
    ‖exp A - exp B‖ ≤ 4 * C * defect A B Y C := by
  obtain ⟨s,hs,h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr
    (zero_le_one : (0:ℝ) ≤ 1)) (f := fun t : ℝ => ‖exp (t • A)‖) (by fun_prop)
  let M := ‖exp (s • A)‖
  have ha : Uniform A M := fun _ ht => h ht
  have hx := (shift_bound ha hb Y hs).trans (mul_le_mul_of_nonneg_left he (add_nonneg ha.nn hb.nn))
  have h' := (norm_sub_norm_le (exp (s • A)) (exp (s • B))).trans hx
  have hm : M+C ≤ 4*C := by
    change M - _ ≤ _ at h'
    linarith only [h',hb s hs]
  have hc := hb.nn
  have ht := shift_bound ha hb Y (Set.right_mem_Icc.mpr zero_le_one)
  rw [one_smul,one_smul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right hm (by unfold defect; positivity))

end AH.Slow
