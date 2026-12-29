module

public import Pairing.BondCollar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds that depend only on the number of sites in the probe -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Rotation

variable {X I ι : Type} [Fintype X] {A B T : Op X} {S : Finset X} {r s q β ρ : ℝ}

theorem cap_sum {D : Finset ι} {w : ι → ℝ} {F : ι → Op X}
    (hw : ∀ i, |w i| ≤ r) (hf : ∀ i ∈ D, Bound (F i) s)
    (hs : 0 ≤ s) (hd : D.card ≤ q) (hr : 0 ≤ r) :
    Bound (∑ i ∈ D, w i • F i) (q*r*s) := by
  have h (i : ι) (hi : i ∈ D) : Bound (w i • F i) (r*s) :=
    ((hf i hi).scale _).mono (mul_le_mul_of_nonneg_right (hw _) hs)
  apply (Bound.sum h).mono
  rw [sum_const,nsmul_eq_mul, mul_assoc q]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

theorem test_sum {D : Finset ι} {w : ι → ℝ} {F : ι → Op X}
    (hw : ∀ i, |w i| ≤ r) (hf : ∀ i ∈ D, |ev T β (A * F i)| ≤ s)
    (hs : 0 ≤ s) (hd : D.card ≤ q) (hr : 0 ≤ r) :
    |ev T β (A * ∑ i ∈ D, w i • F i)| ≤ q*r*s := by
  simp only [Matrix.mul_sum,Matrix.mul_smul,ev_sum,ev_smul]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun i hi => (abs_mul (w i) _).le.trans
    (mul_le_mul (hw _) (hf i hi) (abs_nonneg _) hr))).trans
  rw [sum_const,nsmul_eq_mul,mul_assoc q]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

theorem local_field (a : X → ℝ) (ha : Away S A) :
    ad (field a) A = ∑ x ∈ S, a x • ad (siteN x) A := by
  simp only [field,ad_sum,ad_smul]
  refine (sum_subset (subset_univ _) ?_).symm
  intro x _ hx
  have h (s : Bool) : Commute A (num s x) := (ha x hx s).2.mul_right (ha x hx s).1
  have he : Commute A (siteN x) := (h _).add_right (h _)
  rw [ad,he.eq,sub_self,smul_zero]

theorem away_sum (D : Finset ι) {F : ι → Op X} (w : ι → ℝ)
    (hf : ∀ i ∈ D, Away S (F i)) : Away S (∑ i ∈ D, w i • F i) := by
  intro z hz s
  have h {B : Op X} (hb : ∀ i ∈ D, Commute (F i) B) :
      Commute (∑ i ∈ D, w i • F i) B := by
    rw [commute_iff_eq,Matrix.mul_sum,Matrix.sum_mul]
    exact sum_congr rfl fun i hi => ((hb i hi).smul_left (w i)).eq
  exact ⟨h fun i hi => (hf i hi z hz s).1,h fun i hi => (hf i hi z hz s).2⟩

variable [AddCommGroup X] [Fintype I] (δ : I → X) {w : Arc X I → ℝ} {a : X → ℝ}

def boost (w : Arc X I → ℝ) (S : Finset X) (A : Op X) :=
  ∑ e ∈ touching δ S, edgeWeight w e • aux e.1 (tail δ e) A

def remainder (w : Arc X I → ℝ) (S : Finset X) (A : Op X) :=
  ∑ e ∈ touching δ S, edgeWeight w e • rest e.1 (tail δ e) A

theorem boost_away (w : Arc X I → ℝ) (ha : Away S A) :
    Away (collar δ S) (boost δ w S A) :=
  away_sum _ _ fun _ he => (aux_away ha).mono (collar_inc δ he)

variable (hd : Fintype.card I ≤ 3) (hw : Admissible w a) (hb : Bound A r) (hr : 0 ≤ r)
include hw hb hr

omit [Fintype I] [AddCommGroup X] in
theorem field_bound (ha : Away S A) :
    Bound (ad (field a) A) (40*S.card*r) := by
  rw [local_field a ha]
  have hn (x : X) : Bound (siteN x) 2 :=
    ((hop_bound false x x).add (hop_bound true x x)).mono (by norm_num)
  apply (cap_sum (fun x => (abs_of_nonneg (hw.nn x)).le.trans (hw.cap _))
    (fun x _ => bnd_ad (hn _) hb (by norm_num) hr) (by positivity) le_rfl (by norm_num)).mono
  linarith only

include hd
theorem walk_bound (ha : Away S A) :
    Bound (ad (walk δ w) A) (96*S.card*r) := by
  rw [local_walk δ hw.rev_eq ha]
  have hs : ((touching δ S).card:ℝ) ≤ 6*S.card := by exact_mod_cast touch_size δ hd S
  apply (cap_sum (w := edgeWeight w) (fun e => hw.hop (e,false))
    (fun _ _ => bnd_ad (link_bound ..) hb (by norm_num) hr)
    (by positivity) hs (by norm_num)).mono
  linarith only

theorem boost_bound (S : Finset X) :
    Bound (boost δ w S A) (384*S.card*r) := by
  have hs : ((touching δ S).card:ℝ) ≤ 6*S.card := by exact_mod_cast touch_size δ hd S
  apply (cap_sum (w := edgeWeight w) (fun e => hw.hop (e,false))
    (fun _ _ => aux_bound hb hr ..) (by positivity) hs (by norm_num)).mono
  linarith only

end AH.Effective
