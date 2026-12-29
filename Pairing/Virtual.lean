module

public import Pairing.Occupation
public import Pairing.Stiffness
public import Pairing.Rms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Single occupancy with the density retained

A virtual defect requires an electron on the source or on a neighbouring
site. In the thermal transition inequality we retain the second moment
of the error operator.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace

variable {X I : Type} [Fintype X]

theorem lower_reversed (s : Bool) (x : X) :
    lower s x = (1 - num (!s) x) * c s x := by
  rw [lower,Matrix.mul_sub,Matrix.sub_mul,mul_one,one_mul,
    commute_n_c (s:=!s) (r:=s) (x:=x) (y:=x) (by simp)]

variable [AddCommGroup X] [Fintype I] (δ : I → X) (t U μ β : ℝ)

theorem rms_c (s : Bool) (x : X) :
    rms (H δ t U μ) β (c s x) ≤ Real.sqrt (density δ t U μ β) := by
  apply Real.sqrt_le_sqrt
  rw [← avg_ev]
  exact num_density δ t U μ β s x

theorem rms_hop (s : Bool) (x y : X) :
    rms (H δ t U μ) β (hop s x y) ≤ Real.sqrt (density δ t U μ β) :=
  (rms_contract (H_symm _ _ _ _) β (c_bound _ _).transp _).trans (rms_c δ t U μ β s y)

theorem rms_lower (s : Bool) (x : X) :
    rms (H δ t U μ) β (lower s x) ≤ Real.sqrt (density δ t U μ β) := by
  rw [lower_reversed]
  exact (rms_contract (H_symm _ _ _ _) β (vacancy_bound _ _) _).trans (rms_c δ t U μ β s x)

theorem rms_ad_hop (s r : Bool) (x y z : X) :
    rms (H δ t U μ) β (ad (hop r x y) (lower s z)) ≤ 2 * Real.sqrt (density δ t U μ β) := by
  have h := H_symm δ t U μ
  rw [ad,two_mul]
  apply (rms_sub h β _ _).trans
  exact add_le_add ((rms_contract h β (hop_bound ..) _).trans (rms_lower ..))
    ((rms_contract h β (lower_bound ..) _).trans (rms_hop ..))

theorem rms_incident (s : Bool) (z : X) (e : Arc X I) :
    rms (H δ t U μ) β (ad (bond δ e) (lower s z)) ≤
      4 * Real.sqrt (density δ t U μ β) * incidence δ z e := by
  rw [bond,ad_add]
  by_cases h : 1 ≤ incidence δ z e
  · apply (rms_add (H_symm _ _ _ _) β _ _).trans
    apply (add_le_add (rms_ad_hop ..) (rms_ad_hop ..)).trans
    rw [show 2 * Real.sqrt (density δ t U μ β) + 2 * Real.sqrt (density δ t U μ β) =
      4 * Real.sqrt (density δ t U μ β) by ring]
    exact le_mul_of_one_le_right (by positivity) h
  have hx : dst δ e ≠ z := by intro he; apply h; unfold incidence; rw [ite_eq_left he]; split <;> norm_num
  have hy : src δ e ≠ z := by intro he; apply h; unfold incidence; rw [ite_eq_left he]; split <;> norm_num
  rw [disjoint_lower _ _ hx hy,disjoint_lower _ _ hx hy, add_zero]
  simp [rms,ev,incidence,hx,hy]

theorem rms_error (ht : 0 ≤ t) (s : Bool) (z : X) :
    rms (H δ t U μ) β ((-t) • ad (kinetic δ) (lower s z)) ≤
      16 * Fintype.card I * t * Real.sqrt (density δ t U μ β) := by
  rw [rms_smul (H_symm ..), abs_neg, abs_of_nonneg ht]
  change t * rms _ _ (ad (∑ e, bond δ e) _) ≤ _
  rw [ad_sum]
  apply (mul_le_mul_of_nonneg_left
    ((rms_sum (H_symm ..) β _ _).trans (sum_le_sum fun e _ => rms_incident δ t U μ β s z e)) ht).trans
  rw [← Finset.mul_sum,incidence_mass]
  exact le_of_eq (by ring)

variable {t U μ β}

theorem sing_density (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (s : Bool) (z : X) :
    avg δ t U μ β (sing s z) ≤ Real.exp (-(β*U/4)) +
      16 * (16 * Fintype.card I * t * Real.sqrt (density δ t U μ β) / U)^2 := by
  have h := H_symm δ t U μ
  have he : ad (H δ t U μ) (lower s z) =
      (-t) • ad (kinetic δ) (lower s z) - (-μ) • lower s z := by
    rw [H,ad_sub,ad_sub,ad_smul,ad_smul,ad_smul,lower_N,lower_double,smul_zero,smul_neg,
      neg_smul,neg_smul,sub_zero]
  rw [avg_ev, ← lower_sq]
  refine transition_second h hβ hU (by linarith) (lower_bound ..) ?_ he
  rw [← rms_sq h]
  exact pow_le_pow_left₀ (rms_nonneg ..) (rms_error δ t U μ β ht s z) 2

def virtualRadius (d : ℕ) (t U β n : ℝ) := 2*Real.exp (-(β*U/8)) + 96*d*t/U*Real.sqrt n

theorem rms_mismatch (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (z : X) :
    rms (H δ t U μ) β (mismatch z) ≤
      virtualRadius (Fintype.card I) t U β (density δ t U μ β) := by
  apply le_of_sq_le_sq _ (by unfold virtualRadius; positivity)
  rw [rms_sq (H_symm ..),mismatch_t,mismatch_sq,← avg_ev,mismatch,avg_add]
  apply (add_le_add (sing_density δ ht hU hμ hβ false z)
    (sing_density δ ht hU hμ hβ true z)).trans
  have he : Real.exp (-(β*U/4)) = (Real.exp (-(β*U/8)))^2 := by
    rw [sq,← Real.exp_add]; congr 1; ring
  let v := (Fintype.card I:ℝ)*t/U*Real.sqrt (density δ t U μ β)
  have hv : 0 ≤ v := by unfold v; positivity
  rw [he,virtualRadius,show 16 * Fintype.card I * t * Real.sqrt (density δ t U μ β) / U = 16 * v by
    unfold v; ring,
    show 96 * Fintype.card I * t / U * Real.sqrt (density δ t U μ β) = 96 * v by unfold v; ring]
  nlinarith only [sq_nonneg (Real.exp (-(β*U/8))),sq_nonneg v,
    mul_nonneg (Real.exp_pos (-(β*U/8))).le hv]

end AH
