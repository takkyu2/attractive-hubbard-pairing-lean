module

public import Pairing.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel

/-! # A bound independent of volume for hopping commutators -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace

variable {X I : Type} [Fintype X]

theorem parity_bound (X : Type) [Fintype X] : Bound (parity X) 1 := by
  constructor <;> intro a <;> simp [parity,diagonal_apply,apply_ite abs,Finset.abs_prod]

theorem c_bound (s : Bool) (x : X) : Bound (c s x) 1 := by
  cases s
  · exact (f_bound x).tensor (unit_bound _)
  · exact (parity_bound _).tensor (f_bound x)

theorem vacancy_bound (s : Bool) (x : X) : Bound (1 - num s x) 1 := by
  rw [← c_ct]
  exact (c_bound _ _).unit_mul (c_bound _ _).transp

theorem lower_bound (s : Bool) (x : X) : Bound (lower s x) 1 :=
  (c_bound s x).unit_mul (vacancy_bound (!s) x)

theorem disjoint_lower (r s : Bool) {x y z : X} (hx : x ≠ z) (hy : y ≠ z) :
    ad (hop r x y) (lower s z) = 0 := by
  have hn : ad (hop r x y) (num (!s) z) = 0 := by
    rw [ad, commute_hop (s:=!s) (r:=r) (x:=x) (y:=y) (z:=z) (by simp [hx]) (by simp [hy]),
      sub_self]
  rw [lower, ad_mul', hop_ad, ad_sub', ad_one, hn, ite_eq_right (by simp [Ne.symm hx])]
  simp

theorem local_ad {C : Op X} (hc : Bound C 1) (r : Bool) (x y : X) :
    Bound (ad (hop r x y) C) 2 := by
  rw [ad,show (2:ℝ) = 1+1 by norm_num]
  exact ((hop_bound _ _ _).unit_mul hc).sub (hc.unit_mul (hop_bound _ _ _))

variable [AddCommGroup X] [Fintype I] (δ : I → X)

def incidence (z : X) (a : Arc X I) : ℝ :=
  (if dst δ a = z then 1 else 0) + (if src δ a = z then 1 else 0)

omit [Fintype X] [Fintype I] in
theorem incidence_nn (z : X) (a : Arc X I) : 0 ≤ incidence δ z a := by
  unfold incidence; split_ifs <;> norm_num

theorem incidence_mass (z : X) :
    ∑ a, incidence δ z a = 4 * Fintype.card I := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, incidence, src, dst, Bool.false_eq_true,
    ite_false, ite_true]
  rw [sum_comm]
  have e (i : I) : ∑ x : X, ((if x = z then (1:ℝ) else 0) +
      (if x + δ i = z then 1 else 0) +
      ((if x + δ i = z then 1 else 0) + (if x = z then 1 else 0))) = 4 := by
    simp only [← eq_sub_iff_add_eq, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    norm_num
  simp only [e, sum_const, card_univ, nsmul_eq_mul, mul_comm]

def LocalAt (z : X) (C : Op X) : Prop :=
  Bound C 1 ∧ ∀ (r : Bool) (x y : X), x ≠ z → y ≠ z → ad (hop r x y) C = 0

omit [Fintype I] in
theorem incident_ad {z : X} {C : Op X} (hc : LocalAt z C) (a : Arc X I) :
    Bound (ad (bond δ a) C) (4 * incidence δ z a) := by
  rw [bond,ad_add]
  have h := (local_ad hc.1 false (dst δ a) (src δ a)).add (local_ad hc.1 true (dst δ a) (src δ a))
  by_cases hx : dst δ a = z
  · exact h.mono (by unfold incidence; rw [ite_eq_left hx]; split <;> norm_num)
  by_cases hy : src δ a = z
  · exact h.mono (by unfold incidence; rw [ite_eq_right hx, ite_eq_left hy]; norm_num)
  rw [hc.2 _ _ _ hx hy,hc.2 _ _ _ hx hy, zero_add]
  simp [Bound, incidence, hx, hy]

theorem walk_ad {z : X} {C : Op X} (hc : LocalAt z C) {w : Arc X I → ℝ}
    (hw : ∀ a, |w a| ≤ 2) :
    Bound (ad (walk δ w) C) (32 * Fintype.card I) := by
  rw [walk, ad_sum,show 32 * (Fintype.card I:ℝ) = 8 * (4 * Fintype.card I:ℝ) by ring,
    ← incidence_mass δ z, Finset.mul_sum]
  apply Bound.sum
  intro a _
  rw [ad_smul]
  apply ((incident_ad δ hc a).scale (w a)).mono
  nlinarith only [mul_le_mul_of_nonneg_right (hw a) (incidence_nn δ z a)]

def electric (t U μ : ℝ) (w : Arc X I → ℝ) : Op X :=
  (-t) • walk δ w - U • double X - μ • N X

variable (t U μ : ℝ) {w : Arc X I → ℝ}

theorem electric_symm (hw : ∀ a, w (rev a) = w a) : (electric δ t U μ w).IsSymm := by
  simp only [IsSymm, electric, transpose_smul,transpose_sub,(walk_symm δ hw).eq,
    (N_symm X).eq,(double_symm X).eq]

theorem electric_one : electric δ t U μ (fun _ => 1) = H δ t U μ := by
  simp only [electric, walk, one_smul, bond, H, kinetic]

theorem electric_ad {C : Op X} {z : X} {e : ℝ} (ht : 0 ≤ t) (hc : LocalAt z C)
    (hw : ∀ a, |w a| ≤ 2)
    (he : ad (U • double X + μ • N X) C = e • C) :
    ∃ W, Bound W (32 * Fintype.card I * t) ∧ ad (electric δ t U μ w) C = W - e • C := by
  refine ⟨(-t) • ad (walk δ w) C,?_,?_⟩
  · simpa only [abs_neg,abs_of_nonneg ht,mul_comm t] using (walk_ad δ hc hw).scale (-t)
  rw [electric, ad_sub, ad_sub, ad_smul, ← he,ad_add]
  abel

theorem lower_thermal {β : ℝ} (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (hs : ∀ a, w (rev a) = w a) (hw : ∀ a, |w a| ≤ 2) (s : Bool) (x : X) :
    ev (electric δ t U μ w) β (sing s x) ≤ Real.exp (-(β*U/4)) +
      16 * (32 * Fintype.card I * t/U)^2 := by
  have h : LocalAt x (lower s x) := ⟨lower_bound s x,fun r _ _ => disjoint_lower r s⟩
  have e : ad (U • double X + μ • N X) (lower s x) = (-μ) • lower s x := by
    rw [ad_add,ad_smul,ad_smul,lower_N,lower_double,smul_zero,zero_add,smul_neg,neg_smul]
  obtain ⟨W,hW,hA⟩ := electric_ad δ t U μ ht h hw e
  rw [← lower_sq]
  exact transition_bound (electric_symm δ t U μ hs) hβ hU (by linarith) h.1
    (by positivity) hW hA

end AH
