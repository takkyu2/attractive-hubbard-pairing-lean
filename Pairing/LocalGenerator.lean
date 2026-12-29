module

public import Pairing.LocalSum
public import Pairing.BondCredit
public import Pairing.SpinAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Effective Hamiltonian as a comparison of local generators -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Rotation Wire

variable {X I : Type} [Fintype X] {A : Op X} {S : Finset X}

theorem outside_credit (ha : Away S A) {x y : X} (hx : x ∉ S) (hy : y ∉ S) :
    Commute A (credit x y) := by
  have h {z : X} (hz : z ∉ S) : Commute A (b z) :=
    (ha z hz true).1.mul_right (ha z hz false).1
  have k {z : X} (hz : z ∉ S) : Commute A (b z)ᵀ := by
    rw [b,transpose_mul]
    exact (ha z hz false).2.mul_right (ha z hz true).2
  have d {z : X} (hz : z ∉ S) : Commute A (pair z z) := (k hz).mul_right (h hz)
  have e := (d hx).add_right (d hy)
  have f := (d hx).mul_right (d hy)
  rw [credit,pairEnergy,pairGrad_eq]
  exact (e.add_right e).sub_right ((e.sub_right (((k hx).mul_right (h hy)).add_right
    ((k hy).mul_right (h hx)))).add_right (f.add_right f))

theorem no_defects (hp : Preserves A) : ad (defects X) A = 0 := by
  simp only [defects,ad_sum,ad_zero (hp _),sum_const_zero]

def pairField (a : X → ℝ) := ∑ x, (2*a x) • pair x x

theorem field_eq (hp : Preserves A) (a : X → ℝ) :
    ad (pairField a) A = ad (field a) A := by
  rw [field,pairField,ad_sum,ad_sum]
  apply sum_congr rfl
  intro x _
  rw [ad_smul,ad_smul,siteN,site_decomposition,ad_add,ad_zero (hp _),zero_add,ad_add]
  module

variable [AddCommGroup X] [Fintype I] (δ : I → X)
variable (w : Arc X I → ℝ) (a : X → ℝ)

def rebated := ∑ e : X × I, (edgeWeight w e)^2 • credit e.1 (tail δ e)
def effective := pairField a - rebated δ w

theorem rebated_local (ha : Away S A) :
    ad (rebated δ w) A =
      ∑ e ∈ touching δ S, (edgeWeight w e)^2 • ad (credit e.1 (tail δ e)) A := by
  simp only [rebated,ad_sum,ad_smul]
  refine (sum_subset (subset_univ _) ?_).symm
  intro e _ he
  rw [mem_touch,not_or] at he
  rw [ad_zero (outside_credit ha he.1 he.2).symm,smul_zero]

variable {w a} (hw : Admissible w a) (hδ : Simple δ)
  (ha : Away S A) (hp : Preserves A)
local notation "W" => boost δ w S A
local notation "R" => remainder δ w S A
include hw hδ ha hp

theorem boost_ad : ad (defects X) W =
    (2:ℝ) • (ad (walk δ w) A - R) := by
  rw [local_walk δ hw.rev_eq ha,boost,ad_sum_right,remainder,← sum_sub_distrib,Finset.smul_sum]
  apply sum_congr rfl
  intro e _
  rw [ad_smul_right,aux_defects (ends δ hδ e) hp,smul_comm,smul_sub]

def dressed (δ : I → X) (w : Arc X I → ℝ) (S : Finset X) (l : ℝ) (A : Op X) :=
  A + l • boost δ w S A

theorem dressed_ad {U : ℝ} (hu : 0 < U) (t : ℝ) :
    ad (deformed δ t U w a) (dressed δ w S (t/U) A) =
      scale t U • (ad (field a) A + (t/U) • ad (field a) W -
        (1/2:ℝ) • ad (walk δ w) W) - t • R := by
  rw [dressed,ad_add_right,ad_smul_right,deformed]
  simp only [ad_add,ad_sub,ad_smul,no_defects hp,boost_ad δ hw hδ ha hp,smul_zero]
  rw [show scale t U = 2*(t/U)*t by unfold scale; field_simp]
  have e : (t/U) * (U/2)*2 = t := by field_simp
  simp only [smul_sub,smul_add,smul_smul,zero_sub]
  rw [← mul_assoc (t/U) (U/2) 2,e]
  module

omit hδ hp in
theorem rebated_bound (hd : Fintype.card I ≤ 3) {r : ℝ} (hb : Bound A r) (hr : 0 ≤ r) :
    Bound (ad (rebated δ w) A) (480*S.card*r) := by
  rw [rebated_local δ w ha]
  have hs : ((touching δ S).card:ℝ) ≤ 6*S.card := by exact_mod_cast touch_size δ hd S
  have e (i : X × I) : |(edgeWeight w i)^2| ≤ 4 := by
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hw.hop (i,false)) 2).trans (by norm_num)
  apply (cap_sum e (fun _ _ => bnd_ad (credit_bound ..) hb (by norm_num) hr)
    (by positivity) hs (by norm_num)).mono
  linarith only

end AH.Effective
