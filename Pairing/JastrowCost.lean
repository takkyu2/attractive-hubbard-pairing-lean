module

public import Pairing.JastrowMoments
public import Pairing.JastrowGradient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The cost of inserting a hole in the pair distribution

Density is bounded from below by restricting to an empty neighbourhood.
The second moment on a neighbourhood bounds the trial Dirichlet form.
-/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH.Jastrow

variable {X : Type} [Fintype X] {f : X → X → ℝ} (r : ℝ) (hf : Profile f)
local notation "u" => vector f r

def number (D : Finset X) (a : Bits X) := ∑ z ∈ D, mark z a

theorem field_or_mark (x : X) (a : Bits X) {D : Finset X} (hd : ∀ z, z ∉ D → f x z = 1) :
    1 ≤ field f x a ^ 4 + number D a := by
  by_cases h : ∀ z ∈ D, a z = false
  · rw [field_empty x a hd h,one_pow]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mark_nn ..)
  push Not at h
  obtain ⟨z,hz,hb⟩ := h
  have he : 1 ≤ number D a := by
    have hm : mark z a = 1 := by simp [mark,show a z = true by simpa using hb]
    exact hm.symm.le.trans (single_le_sum (fun i _ => mark_nn i a) hz)
  exact he.trans (le_add_of_nonneg_left (by positivity))

include hf

theorem occupied_lower (x : X) {D : Finset X} (hd : ∀ z, z ∉ D → f x z = 1)
    (hs : D.card * r^2 ≤ 1/2) :
    r^2/2 * mass u ≤ bracket u (pair x x) := by
  have hn := E_mono u (fun a => field_or_mark x a hd)
  have he : E u (fun a => field f x a ^ 4 + number D a) =
      E u (fun a => field f x a ^ 4) + ∑ z ∈ D, E u (mark z) := by
    rw [← E_sum]
    simp only [E,number,add_mul,Finset.sum_add_distrib]
  rw [E_const,he] at hn
  have hh := sum_le_sum (s := D) fun z _ => single_cap r hf z
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hh
  have ha := hh.trans (mul_le_mul_of_nonneg_right hs (mass_nonneg _))
  rw [← E_pair u (paired f r),single_eq r hf]
  linarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg r),
    mul_le_mul_of_nonneg_left ha (sq_nonneg r)]

theorem mixed_mark (x y : X) :
    E u (fun a => mark x a * mark y a) ≤
      ((if y = x then r^2 else 0) + (r^2)^2) * mass u := by
  by_cases h : x = y
  · subst y
    simp only [← sq,mark_sq,ite_true]
    exact (single_cap r hf x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (mass_nonneg _))
  rw [ite_eq_right (Ne.symm h),zero_add]
  exact (joint_cap r hf h).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hf.pos ..) (hf.le ..))) (mass_nonneg _))

theorem pair_count (D : Finset X) (hd : D.card * r^2 ≤ 1) (z : X) :
    E u (fun a => mark z a * number D a) ≤ 2 * r^2 * mass u := by
  have e : E u (fun a => mark z a * number D a) =
      ∑ y ∈ D, E u (fun a => mark z a * mark y a) := by
    rw [← E_sum u D (fun y a => mark z a * mark y a)]
    simp only [number,Finset.mul_sum]
  rw [e]
  apply (sum_le_sum fun y _ => mixed_mark r hf z y).trans
  rw [← Finset.sum_mul,sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _)
  split <;> linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg r),sq_nonneg r]

theorem gradient_point (x y : X) (D : Finset X)
    (hd : ∀ z, z ∉ D → f x z = f y z) (a : Bits X) :
    (field f x a ^ 2 - field f y a ^ 2)^2 ≤
      4 * ∑ z ∈ D, (f x z - f y z)^2 * (mark z a * number D a) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (field_diff hf x y a) 2
  rw [sq_abs,mul_pow] at h
  have e : (∑ z, |factor f x a z - factor f y a z|) =
      ∑ z ∈ D, (|f x z - f y z| * mark z a) * mark z a := by
    rw [← sum_subset (subset_univ D) (f := fun z => |factor f x a z - factor f y a z|)
      (fun z _ hz => by simp [factor,hd z hz])]
    exact sum_congr rfl fun z _ => by unfold factor mark; split <;> simp
  rw [e,show (2:ℝ)^2 = 4 by norm_num] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs := sum_mul_sq_le_sq_mul_sq D (fun z => |f x z - f y z| * mark z a)
    (fun z => mark z a)
  apply hs.trans_eq
  simp only [number,mul_pow,sq_abs,mark_sq,Finset.sum_mul,mul_assoc]

theorem gradient_cost (x y : X) (D : Finset X)
    (hd : ∀ z, z ∉ D → f x z = f y z) (hs : D.card * r^2 ≤ 1) :
    bracket u (pairGrad x y) ≤ 8 * (r^2)^2 * mass u * ∑ z, (f x z - f y z)^2 := by
  have e : bracket u (pairGrad x y) =
      r^2 * E u (fun a => (field f x a ^ 2 - field f y a ^ 2)^2) := by
    rw [pairGrad,← mass_mul,Matrix.sub_mul,mass_sum,E,Finset.mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [Matrix.sub_apply,remove r hf,remove r hf]
    ring
  rw [e]
  apply (mul_le_mul_of_nonneg_left (E_mono u (gradient_point hf x y D hd)) (sq_nonneg r)).trans
  rw [E_mul,E_sum u D (fun z a => (f x z - f y z)^2 * (mark z a * number D a))]
  have h (z : X) : E u (fun a => (f x z - f y z)^2 * (mark z a * number D a)) ≤
      (f x z - f y z)^2 * (2 * r^2 * mass u) := by
    rw [E_mul]
    exact mul_le_mul_of_nonneg_left (pair_count r hf D hs z) (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := D) fun z _ => h z) (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg r)).trans
  rw [← Finset.sum_mul]
  have ha := sum_le_sum_of_subset_of_nonneg (subset_univ D)
    (fun z _ _ => sq_nonneg (f x z - f y z))
  linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg (sq_nonneg (r^2)) (mass_nonneg u))]

end AH.Jastrow
