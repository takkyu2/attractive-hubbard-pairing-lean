module

public import Pairing.Mask
public import Pairing.Incident
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Erasing one of a set of pinned single occupations -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wire

variable {X : Type} [Fintype X] (M : Sites X) (s : Bool) (x : X)

theorem mask_sq : mask M * mask M = mask M := by
  rw [mask,diagonal_mul_diagonal]
  congr 1
  funext a
  split <;> simp

theorem mask_symm : (mask M).IsSymm := diagonal_transpose _

theorem mask_empty : mask (∅ : Sites X) = 1 := by
  simp [mask,fixedSpin]

theorem mask_bound : Bound (mask M) 1 := by
  constructor <;> intro i <;> simp [mask,diagonal_apply,apply_ite abs] <;> split <;> norm_num

theorem spin_lower (z : X) : Shift (spin z) (lower s x) (-(sign s * pin z x)) := by
  have e : Shift (spin z) (1 - num (!s) x) 0 := by
    intro a b h
    by_cases ha : a = b
    · rw [ha,sub_self]
    exact False.elim (h (by simp [num_diag,ha]))
  simpa only [add_zero] using! (spin_c z s x).mul e

theorem mask_after (hx : (x,s) ∉ M) :
    mask M * (lower s x * mask (insert (x,s) M)) = lower s x * mask (insert (x,s) M) := by
  ext a b
  rw [mask,mask,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : lower s x a b = 0
  · simp [h]
  by_cases hf : fixedSpin (insert (x,s) M) b
  · have he : fixedSpin M a := by
      rintro ⟨y,u⟩ hu
      have hy : spin y b = sign u := hf (y,u) (mem_insert_of_mem hu)
      have hn : x ≠ y := by
        rintro rfl
        have hb : spin x b = sign s := hf (x,s) (mem_insert_self ..)
        have he := hb.symm.trans hy
        cases s <;> cases u <;> first | exact hx hu | norm_num [sign] at he
      have hr := spin_lower s x y a b h
      simp only [pin,ite_eq_right hn,mul_zero,neg_zero] at hr
      exact (sub_eq_zero.mp hr).trans hy
    rw [ite_eq_left he,one_mul]
  rw [ite_eq_right hf,mul_zero,mul_zero]

variable {M s x}

theorem pin_sing (hm : (x,s) ∈ M) : sing s x * mask M = mask M := by
  ext a b
  simp only [mask,sing,num_diag,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sub_apply]
  by_cases h : fixedSpin M b
  · have he : spin x b = sign s := h (x,s) hm
    rw [spin_at] at he
    by_cases ha : a = b
    · subst a
      cases s <;> cases hu : b.1 x <;> cases hd : b.2 x <;> norm_num [hu,hd,sign] at he <;> norm_num [hu,hd,h]
    simp [ha]
  simp [diagonal_apply,h]
  rintro rfl; exact h

theorem mask_kill (hm : (x,s) ∈ M) {T : Op X} {q : ℝ} (hq : q ≠ 0)
    (ht : Shift (spin x) T q) : mask M * T * mask M = 0 := by
  ext a b
  rw [mask,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.zero_apply]
  split
  · rename_i ha
    split
    · rename_i hb
      have e : T a b = 0 := by
        by_contra he
        have h := ht _ _ he
        have h1 : spin x a = sign s := ha (x,s) hm
        have h2 : spin x b = sign s := hb (x,s) hm
        rw [h1,h2,sub_self] at h
        exact hq h.symm
      rw [e,mul_zero,zero_mul]
    rw [mul_zero]
  rw [zero_mul,zero_mul]

theorem mask_partial (hm : (x,s) ∈ M) :
    (lower s x * mask M)ᵀ * (lower s x * mask M) = mask M := by
  rw [transpose_mul,(mask_symm M).eq,mul_assoc,← mul_assoc (lower s x)ᵀ,
    lower_sq,pin_sing hm,mask_sq]

end AH.Wire
