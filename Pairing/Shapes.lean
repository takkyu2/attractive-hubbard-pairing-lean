module

public import Pairing.ProfileTrial
public import Pairing.JastrowRadius
public import Pairing.Planar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Constant and logarithmic trial profiles, including periodic images -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Jastrow
open Planar

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {ν K : ℝ}

def flat (x y : X) := if x = y then (0:ℝ) else 1

omit [Fintype I] in
theorem flat_shape (δ : I → X) (hv : ν ≤ 1) :
    Shape δ flat (activity ν 1) 1 := by
  constructor
  · constructor
    · intro x y; unfold flat; split <;> norm_num
    · intro x y; unfold flat; split <;> norm_num
    · intro x y; simp [flat,eq_comm]
    · intro x; simp [flat]
  · intro x
    refine ⟨{x},fun z hz => ?_,?_⟩
    · simp only [mem_singleton] at hz
      simp [flat,Ne.symm hz]
    simp only [card_singleton,Nat.cast_one,one_mul,activity,mul_one]
    linarith only [hv]
  · intro x i
    have h (z : X) : (flat x z - flat (x+δ i) z)^2 ≤
        (if z = x then (1:ℝ) else 0) + (if z = x+δ i then 1 else 0) := by
      unfold flat
      rw [show x = z ↔ z = x from eq_comm,show x+δ i = z ↔ z = x+δ i from eq_comm]
      split_ifs <;> norm_num
    apply (sum_le_sum (fun z _ => h z)).trans
    norm_num [sum_add_distrib]
  · intro x i; unfold flat; split <;> norm_num

variable {n : ℕ}
theorem rad_neg (z : Coord n) : rad (-z) = rad z := by
  by_cases h : z = 0
  · simp [h]
  have : NeZero z := ⟨h⟩
  unfold rad
  rw [ZMod.val_neg_of_ne_zero z,Nat.sub_sub_self (ZMod.val_lt z).le,min_comm]

theorem radius_neg (z : Plane n) : R (-z) = R z := by simp [R,rad_neg]

theorem radius_step (i : Bool) : R (square n i) = 1 := by
  cases i <;> simp [R,square,rad,val_one_coord,side]

theorem harmonic_mono {a b : ℕ} (h : a ≤ b) : harmonicSum a ≤ harmonicSum b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; positivity)

theorem harmonic_one {q : ℕ} (h : 1 ≤ q) : 1 ≤ harmonicSum q := by
  simpa [harmonicSum] using harmonic_mono h

def hole (q : ℕ) (x y : Plane n) := shellField q (harmonicSum q)⁻¹ (x-y)

theorem hole_profile {q : ℕ} (hq : 1 ≤ q) : Profile (hole q (n := n)) := by
  have hp := zero_lt_one.trans_le (harmonic_one hq)
  constructor
  · intro x y
    exact mul_nonneg (inv_nonneg.mpr hp.le) (harmonic_nonneg _)
  · intro x y
    exact inv_mul_le_iff₀ hp |>.mpr (by rw [mul_one]; exact harmonic_mono (min_le_left ..))
  · intro x y
    unfold hole shellField
    rw [← neg_sub x y,radius_neg]
  · intro x
    simp [hole,shellField,R_zero,harmonicSum]

set_option maxHeartbeats 700000 in
theorem hole_grad (q : ℕ) (x : Plane n) (i : Bool) :
    ∑ z, (hole q x z - hole q (x+square n i) z)^2 ≤
      8 * (harmonicSum q)⁻¹ ^ 2 * harmonicSum q := by
  let g := shellField (n := n) q (harmonicSum q)⁻¹
  have he : (∑ z, (hole q x z - hole q (x+square n i) z)^2) =
      ∑ z, (g z - g (z+square n i))^2 := by
    rw [← Equiv.sum_comp (Equiv.subLeft x) (fun z => (g z - g (z+square n i))^2)]
    apply sum_congr rfl
    intro z _
    change (g (x-z) - g (x+square n i-z))^2 = _
    rw [add_sub_right_comm]
    rfl
  rw [he]
  apply le_trans _ (shell_energy n q (harmonicSum q)⁻¹)
  change _ ≤ Dirichlet (square n) g
  conv_rhs => rw [Dirichlet,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_le_sum
  intro z _
  apply le_trans _ (single_le_sum (f := fun j =>
    ∑ b, grad (square n) g ((z,j),b)^2) (fun j _ => sum_nonneg fun b _ => sq_nonneg _)
    (mem_univ i))
  simpa only [grad,AH.dst,AH.src,ite_true] using single_le_sum
    (f := fun b => grad (square n) g ((z,i),b)^2) (fun b _ => sq_nonneg _) (mem_univ true)

theorem hole_shape (n : ℕ) (hv : 0 < ν) (hv' : ν ≤ 1) (hk : 4 ≤ K)
    (hs : (K+1)^2 * ν ≤ 1) :
    ∃ q : ℕ, Shape (square n) (hole q) (activity ν (logCell K ν)) (logCell K ν) := by
  obtain ⟨q,hq,hM,hR⟩ := radius_exists hv hv' hk hs
  have hh := harmonic_one hq
  have hp := zero_lt_one.trans_le hh
  have hm := zero_lt_one.trans_le (one_le_logCell hk hv hv')
  have hv0 : 0 ≤ activity ν (logCell K ν) := by unfold activity; positivity
  refine ⟨q,hole_profile hq,?_,?_,?_⟩
  · intro x
    let D := (ball n q).image (Equiv.subLeft x)
    refine ⟨D,?_,?_⟩
    · intro z hz
      have h : q ≤ R (x-z) := by
        by_contra! h
        exact hz (mem_image.mpr ⟨x-z,by simp [ball,h.le],sub_sub_cancel x z⟩)
      rw [hole,shellField,min_eq_left h,inv_mul_cancel₀ hp.ne']
    have hc : (D.card:ℝ) ≤ (2*(q:ℝ)+1)^2 := by
      exact_mod_cast card_image_le.trans (ball_card n q)
    exact (mul_le_mul_of_nonneg_right hc hv0).trans hR
  · intro x i
    apply (hole_grad q x i).trans
    field_simp
    linarith only [hM]
  · intro x i
    rw [hole,shellField,sub_add_cancel_left,radius_neg,radius_step,min_eq_right hq,
      show harmonicSum 1 = 1 by simp [harmonicSum],mul_one]
    have h : (harmonicSum q)⁻¹ ≤ 8 / logCell K ν := by field_simp; linarith only [hM]
    apply le_trans _ h
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hh) (by norm_num)

end AH.Jastrow
