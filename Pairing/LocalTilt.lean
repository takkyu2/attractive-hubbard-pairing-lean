module

public import Pairing.DefectCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Local chemical potentials and hopping strengths -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace

variable {X I : Type} [Fintype X]
def field (a : X → ℝ) := ∑ x, a x • siteN x

theorem field_symm (a : X → ℝ) : (field a).IsSymm := by
  simp only [IsSymm,field,transpose_sum,transpose_smul,siteN,transpose_add,(num_symm ..).eq]

theorem field_lower (a : X → ℝ) (s : Bool) (x : X) :
    ad (field a) (lower s x) = -(a x) • lower s x := by
  have e (y : X) (hy : y ≠ x) : ad (siteN y) (lower s x) = 0 := by
    rw [siteN,ad_add]
    exact (congrArg₂ (· + ·) (disjoint_lower false s hy hy)
      (disjoint_lower true s hy hy)).trans (zero_add _)
  have h : ad (siteN x) (lower s x) = -lower s x := by
    have hh := lower_N s x
    change ad (∑ y, siteN y) _ = _ at hh
    rwa [ad_sum,sum_eq_single x (fun y _ hy => e y hy) (by simp)] at hh
  simp only [field,ad_sum,ad_smul]
  rw [sum_eq_single x (fun y _ hy => by rw [e y hy,smul_zero]) (by simp),
    h,smul_neg,neg_smul]

variable [AddCommGroup X] [Fintype I] (δ : I → X) (t U : ℝ) (w : Arc X I → ℝ) (a : X → ℝ)

def deformed := (U/2) • defects X - t • walk δ w + scale t U • field a

theorem deformed_symm (hw : ∀ e, w (rev e) = w e) : (deformed δ t U w a).IsSymm := by
  simp only [IsSymm,deformed,transpose_add,transpose_sub,transpose_smul,
    (walk_symm δ hw).eq, (field_symm ..).eq,defects,transpose_sum,mismatch_t]

theorem deformed_one (ν : ℝ) :
    deformed δ t U (fun _ => 1) (fun _ => (4*Fintype.card I-ν)/2) =
      H δ t U (chem (Fintype.card I) t U ν) := by
  rw [deformed,← electric_one,electric,defects_eq,field,← Finset.smul_sum,
    show (∑ x : X, siteN x) = N X from rfl,chem]
  module

structure Admissible (w : Arc X I → ℝ) (a : X → ℝ) : Prop where
  rev_eq : ∀ e, w (rev e) = w e
  hop : ∀ e, |w e| ≤ 2
  nn : ∀ x, 0 ≤ a x
  cap : ∀ x, a x ≤ 10

variable {t U w a} {β ν : ℝ} (h : Region t U ν β)
  (hd : Fintype.card I = 2 ∨ Fintype.card I = 3) (hw : Admissible w a)
local notation "A" => deformed δ t U w a
include h hd hw

theorem lower_deformed (s : Bool) (x : X) :
    ev A β (sing s x) ≤ Real.exp (-(β*U/4)) + 16 * (32 * Fintype.card I * t/U)^2 := by
  have hc := h.window.cold hd
  have ht := h.ht
  have e : ad A (lower s x) =
      (-t) • ad (walk δ w) (lower s x) - (U/2 + scale t U * a x) • lower s x := by
    rw [deformed,ad_add,ad_sub,ad_smul,ad_smul,ad_smul,defects_eq,ad_sub,ad_add,
      lower_N,lower_double,field_lower]
    module
  have hb : LocalAt x (lower s x) := ⟨lower_bound s x,fun r _ _ => disjoint_lower r s⟩
  have hm := (walk_ad δ hb hw.hop).scale (-t)
  rw [abs_neg,abs_of_pos ht,mul_comm t] at hm
  rw [← lower_sq]
  exact transition_bound (deformed_symm δ t U w a hw.rev_eq) hc.hβ h.hU
    (le_add_of_nonneg_right (mul_nonneg hc.Jpos.le (hw.nn _))) hb.1 (by positivity) hm e

theorem rare_deformed : Rare A β (1000*(t/U)) := by
  have hc := h.window.cold hd
  have ht := h.ht
  have hU := h.hU
  have hr : 0 ≤ t/U := by positivity
  have hs := div_le_one hU |>.mpr hc.t_le
  have he : Real.exp (-(β*U/8)) ≤ 32 * (t/U) :=
    hc.exp_small.trans (by rw [sq]; gcongr; exact mul_le_of_le_one_right hr hs)
  have ha := deformed_symm δ t U w a hw.rev_eq
  refine ⟨ha,fun x => le_of_sq_le_sq ?_ (by positivity)⟩
  rw [rms_sq ha,mismatch_t,mismatch_sq,mismatch,ev_add]
  apply (add_le_add (lower_deformed δ h hd hw false x) (lower_deformed δ h hd hw true x)).trans
  have e : Real.exp (-(β*U/4)) = (Real.exp (-(β*U/8)))^2 := by
    rw [sq,← Real.exp_add]; congr 1; ring
  rw [e,mul_div_assoc (32*(Fintype.card I:ℝ)) t U]
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le he 2
  rcases hd with hd|hd <;> rw [hd] <;> norm_num <;> nlinarith only [hh,sq_nonneg (t/U)]

end AH.Effective
