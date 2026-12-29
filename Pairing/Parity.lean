module

public import Pairing.Virtual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.GCongr

/-! # Odd-site selection and quantitative bounds for a Gibbs average -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace

variable {X I : Type} [Fintype X]

def OddAt (x : X) (B : Op X) := mismatch x * B + B * mismatch x = B

variable {x y z : X} {A B C : Op X}

theorem OddAt.add (h : OddAt x B) (k : OddAt x C) : OddAt x (B+C) := by
  rw [OddAt,Matrix.mul_add,Matrix.add_mul,add_add_add_comm,h,k]

theorem OddAt.sub (h : OddAt x B) (k : OddAt x C) : OddAt x (B-C) := by
  rw [OddAt,Matrix.mul_sub,Matrix.sub_mul,sub_add_sub_comm,h,k]

theorem OddAt.transp (h : OddAt x B) : OddAt x Bᵀ := by
  have e := congrArg Matrix.transpose h
  rwa [transpose_add,transpose_mul,transpose_mul,mismatch_t,add_comm] at e

theorem OddAt.mul_left (h : OddAt x B) (k : Commute (mismatch x) C) : OddAt x (C*B) := by
  rw [OddAt,← mul_assoc,k.eq,mul_assoc,mul_assoc C B,← Matrix.mul_add,h]

theorem OddAt.mul_right (h : OddAt x B) (k : Commute (mismatch x) C) : OddAt x (B*C) := by
  rw [OddAt,← mul_assoc,mul_assoc B C,← k.eq,← mul_assoc,← Matrix.add_mul,h]

theorem OddAt.commutator (h : OddAt x B) (k : Commute (mismatch x) C) :
    OddAt x (ad B C) :=
  (h.mul_right k).sub (h.mul_left k)

theorem OddAt.estimate (h : OddAt x B) (ha : A.IsSymm) (β : ℝ) :
    |ev A β B| ≤ rms A β (mismatch x) * (rms A β B + rms A β Bᵀ) := by
  have e : ev A β B = ev A β ((mismatch x)ᵀ * B) + ev A β ((mismatch x)ᵀ * Bᵀ) := by
    conv_lhs => rw [← h,ev_add]
    rw [← ev_t ha β (B * mismatch x),transpose_mul,mismatch_t]
  rw [e,mul_add]
  exact (abs_add_le ..).trans (add_le_add (rms_CS ha β _ _) (rms_CS ha β _ _))

theorem odd_hop (s : Bool) (h : x ≠ y) : OddAt x (hop s x y) := hop_split s h

theorem odd_hop' (s : Bool) (h : x ≠ y) : OddAt y (hop s x y) := by
  rw [← hop_t]; exact (odd_hop _ h.symm).transp

theorem even_hop (s : Bool) (hx : x ≠ z) (hy : y ≠ z) :
    Commute (mismatch z) (hop s x y) := by
  have h (r : Bool) : Commute (num r z) (hop s x y) :=
    commute_hop (by simp [hx]) (by simp [hy])
  rw [mismatch_expand false]
  exact ((h _).add_left (h _)).sub_left (((h _).mul_left (h _)).add_left ((h _).mul_left (h _)))

theorem even_num (s : Bool) (x z : X) : Commute (mismatch z) (num s x) := by
  have h (r : Bool) : Commute (num r z) (num s x) := commute_n ..
  rw [mismatch_expand false]
  exact ((h _).add_left (h _)).sub_left (((h _).mul_left (h _)).add_left ((h _).mul_left (h _)))

theorem b_bound (x : X) : Bound (b x) 1 := (c_bound ..).unit_mul (c_bound ..)

theorem num_b (s : Bool) (x : X) : num s x * b x = 0 := by
  cases s
  · rw [b, ← mul_assoc,commute_n_c (s:=false) (r:=true) (x:=x) (y:=x) (by simp),
      mul_assoc, n_c, mul_zero]
  · rw [b,← mul_assoc,n_c,zero_mul]

theorem b_num (s : Bool) (x : X) : b x * num s x = b x := by
  cases s
  · rw [b,mul_assoc,c_n]
  · rw [b,mul_assoc,← commute_n_c (s:=true) (r:=false) (x:=x) (y:=x) (by simp),
      ← mul_assoc,c_n]

theorem mismatch_b (x : X) : mismatch x * b x = 0 := by
  simp only [mismatch_expand false,Matrix.sub_mul,Matrix.add_mul,mul_assoc,num_b,
    mul_zero, add_zero,sub_zero]

theorem b_mismatch (x : X) : b x * mismatch x = 0 := by
  simp only [mismatch_expand false,Matrix.mul_sub,Matrix.mul_add,← mul_assoc,b_num,sub_self]

theorem num_b_ne (s : Bool) (h : x ≠ y) : Commute (num s x) (b y) :=
  (show Commute (num s x) (c true y) from commute_n_c (by simp [h.symm])).mul_right
    (commute_n_c (by simp [h.symm]) : Commute (num s x) (c false y))

theorem even_b (x z : X) : Commute (mismatch z) (b x) := by
  by_cases h : z = x
  · subst z; exact (mismatch_b x).trans (b_mismatch x).symm
  have k (r : Bool) := num_b_ne r h
  rw [mismatch_expand false]
  exact ((k _).add_left (k _)).sub_left (((k _).mul_left (k _)).add_left ((k _).mul_left (k _)))

theorem even_bt (x z : X) : Commute (mismatch z) (b x)ᵀ := by
  have h := congrArg Matrix.transpose (even_b x z).eq
  rw [transpose_mul,transpose_mul,mismatch_t] at h
  exact h.symm

variable [AddCommGroup X] [Fintype I] (δ : I → X) {t U μ β : ℝ}

theorem OddAt.cap (h : OddAt z B) {r : ℝ} (hb : Bound B r) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β) :
    |avg δ t U μ β B| ≤ 2*r*defectRadius (Fintype.card I) t U β := by
  have k := H_symm δ t U μ
  have hm : rms (H δ t U μ) β (mismatch z) ≤ defectRadius (Fintype.card I) t U β := by
    apply le_of_sq_le_sq _ (radius_nn _ ht hU.le _)
    rw [rms_sq k,mismatch_t,mismatch_sq,← electric_one]
    exact density_mismatch δ ht hU hμ hβ (fun _ => rfl) (by intro; norm_num) z
  rw [avg_ev]
  apply (h.estimate k β).trans
  rw [mul_comm (2*r),two_mul]
  exact mul_le_mul hm (add_le_add (rms_bound k β hb hr) (rms_bound k β hb.transp hr))
    (add_nonneg (rms_nonneg ..) (rms_nonneg ..)) (radius_nn _ ht hU.le _)

end AH
