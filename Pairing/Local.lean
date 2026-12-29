module

public import Pairing.Transition
public import Pairing.Tilt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local algebra of an electron removed from a singly occupied site -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker

namespace AH
namespace GibbsTrace
variable {ι : Type} [Fintype ι]

theorem ad_add (A B C : SqR ι) : ad (A+B) C = ad A C + ad B C := by
  unfold ad; noncomm_ring

theorem ad_sub (A B C : SqR ι) : ad (A-B) C = ad A C - ad B C := by
  unfold ad; noncomm_ring

theorem ad_smul (r : ℝ) (A B : SqR ι) : ad (r • A) B = r • ad A B := by
  rw [ad, ad, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem ad_sum {α : Type} (S : Finset α) (A : α → SqR ι) (B : SqR ι) :
    ad (∑ x ∈ S, A x) B = ∑ x ∈ S, ad (A x) B := by
  simp only [ad, Finset.mul_sum, Finset.sum_mul, sum_sub_distrib]

theorem ad_mul (A B C : SqR ι) : ad (A*B) C = A * ad B C + ad A C * B := by
  unfold ad; noncomm_ring

theorem ad_mul' (A B C : SqR ι) : ad A (B*C) = ad A B*C + B*ad A C := by
  unfold ad; noncomm_ring

theorem ad_sub' (A B C : SqR ι) : ad A (B-C) = ad A B - ad A C := by
  unfold ad; noncomm_ring

theorem ad_one [DecidableEq ι] (A : SqR ι) : ad A 1 = 0 := by simp [ad]

end GibbsTrace
open GibbsTrace
variable {X : Type} [Fintype X]

theorem c_nil (s : Bool) (x : X) : c s x * c s x = 0 := by
  cases s <;> simp only [c, Bool.false_eq_true, ite_true, ite_false, ← mul_kronecker_mul,
    f_nil,zero_kronecker,kronecker_zero]

theorem c_ct (s : Bool) (x : X) : c s x * (c s x)ᵀ = 1 - num s x := by
  have h := c_car s s x x
  rw [ite_eq_left ⟨rfl,rfl⟩] at h
  exact eq_sub_of_add_eq h

theorem n_c (s : Bool) (x : X) : num s x * c s x = 0 := by
  rw [num, mul_assoc, c_nil, mul_zero]

theorem c_n (s : Bool) (x : X) : c s x * num s x = c s x := by
  rw [num, ← mul_assoc, c_ct, Matrix.sub_mul, one_mul, n_c, sub_zero]

theorem n_sq (s : Bool) (x : X) : num s x * num s x = num s x := by
  conv_lhs => lhs; rw [num]
  rw [mul_assoc,c_n]; rfl

theorem hop_ad (s r : Bool) (x y z : X) :
    ad (hop s x y) (c r z) = if r = s ∧ z = x then -c s y else 0 := by
  have h := eq_neg_of_add_eq_zero_left (c_anti s r y z)
  have k := eq_sub_of_add_eq (c_car r s z x)
  rw [ad,hop,mul_assoc, h, ← mul_assoc (c r z), k, Matrix.sub_mul,
    mul_neg, ← mul_assoc]
  split <;> simp
  abel

theorem num_ad (s r : Bool) (x y : X) :
    ad (num s x) (c r y) = if r = s ∧ y = x then -c s x else 0 :=
  hop_ad s r x x y

theorem commute_n_c {s r : Bool} {x y : X} (h : ¬(r = s ∧ y = x)) :
    num s x * c r y = c r y * num s x := by
  apply sub_eq_zero.mp
  exact (num_ad s r x y).trans (ite_eq_right h)

theorem commute_n_ct {s r : Bool} {x y : X} (h : ¬(r = s ∧ y = x)) :
    num s x * (c r y)ᵀ = (c r y)ᵀ * num s x := by
  have e := congrArg Matrix.transpose (commute_n_c h)
  rw [transpose_mul, transpose_mul, (num_symm _ _).eq] at e
  exact e.symm

theorem commute_n (s r : Bool) (x y : X) :
    num s x * num r y = num r y * num s x := by
  by_cases e : r = s ∧ y = x
  · rw [e.1,e.2]
  change num s x * ((c r y)ᵀ * c r y) = ((c r y)ᵀ * c r y) * num s x
  rw [← mul_assoc, commute_n_ct e, mul_assoc, commute_n_c e, ← mul_assoc]

theorem commute_hop {s r : Bool} {x y z : X} (hx : ¬(r = s ∧ x = z)) (hy : ¬(r = s ∧ y = z)) :
    num s z * hop r x y = hop r x y * num s z := by
  rw [hop, ← mul_assoc, commute_n_ct hx, mul_assoc, commute_n_c hy, ← mul_assoc]

def sing (s : Bool) (x : X) := num s x * (1 - num (!s) x)
def mismatch (x : X) := sing false x + sing true x
def lower (s : Bool) (x : X) := c s x * (1 - num (!s) x)

theorem sing_t (s : Bool) (x : X) : (sing s x)ᵀ = sing s x := by
  rw [sing, transpose_mul, transpose_sub, transpose_one, (num_symm _ _).eq, (num_symm _ _).eq,
    Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, commute_n]

theorem sing_sq (s : Bool) (x : X) : sing s x * sing s x = sing s x := by
  have e : (1 - num (!s) x) * num s x = num s x * (1 - num (!s) x) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, one_mul,mul_one,commute_n]
  rw [sing, mul_assoc, ← mul_assoc (1 - _), e, ← mul_assoc, ← mul_assoc, n_sq,
    mul_assoc, Matrix.sub_mul, one_mul, Matrix.mul_sub (num (!s) x), mul_one, n_sq, sub_self, sub_zero]

theorem sing_cross (s : Bool) (x : X) : sing s x * sing (!s) x = 0 := by
  rw [sing, sing, mul_assoc, ← mul_assoc (1 - _), Matrix.sub_mul, one_mul, n_sq, sub_self,
    zero_mul, mul_zero]

theorem mismatch_t (x : X) : (mismatch x)ᵀ = mismatch x := by
  rw [mismatch, transpose_add, sing_t, sing_t]

theorem mismatch_sq (x : X) : mismatch x * mismatch x = mismatch x := by
  rw [mismatch, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, sing_sq, sing_sq,
    show sing false x * sing true x = 0 from sing_cross false x,
    show sing true x * sing false x = 0 from sing_cross true x,add_zero, zero_add]

theorem lower_sq (s : Bool) (x : X) : (lower s x)ᵀ * lower s x = sing s x := by
  rw [lower, transpose_mul, transpose_sub, transpose_one, (num_symm _ _).eq, mul_assoc,
    ← mul_assoc (c s x)ᵀ]
  change (1 - num (!s) x) * (num s x * (1 - num (!s) x)) = _
  rw [← mul_assoc, Matrix.sub_mul, one_mul, commute_n (!s), Matrix.sub_mul,
    mul_assoc, Matrix.mul_sub (num (!s) x), mul_one, n_sq, sub_self, mul_zero, sub_zero]; rfl

theorem lower_N (s : Bool) (x : X) : ad (N X) (lower s x) = -lower s x := by
  have hn (r : Bool) (y : X) : ad (num r y) (num (!s) x) = 0 := by
    rw [ad, commute_n r, sub_self]
  have h : ad (N X) (num (!s) x) = 0 := by simp [N,ad_sum,ad_add,hn]
  have e : ad (N X) (c s x) = -c s x := by
    cases s <;> simp [N, ad_sum, ad_add, num_ad]
  rw [lower, ad_mul', ad_sub', ad_one, h, sub_self, mul_zero, add_zero, e, neg_mul]

theorem lower_double (s : Bool) (x : X) : ad (double X) (lower s x) = 0 := by
  have hn (r : Bool) (y : X) : ad (num r y) (num (!s) x) = 0 := by
    rw [ad, commute_n r, sub_self]
  have h : ad (double X) (num (!s) x) = 0 := by simp [double,ad_sum,ad_mul,hn]
  have e : ad (double X) (c s x) = -(num (!s) x * c s x) := by
    rw [double, ad_sum, sum_eq_single x]
    · cases s
      · rw [ad_mul, num_ad, num_ad, ite_eq_right (by simp), ite_eq_left ⟨rfl,rfl⟩,
          mul_zero, zero_add, neg_mul, Bool.not_false, commute_n_c (s:=true) (r:=false) (x:=x) (y:=x) (by simp)]
      · simp [ad_mul,num_ad]
    · intro y _ hy
      simp [ad_mul,num_ad,Ne.symm hy]
    simp
  rw [lower, ad_mul', ad_sub', ad_one, h, sub_self, mul_zero, add_zero, e, neg_mul,
    commute_n_c (s:=!s) (r:=s) (x:=x) (y:=x) (by simp), mul_assoc,
    Matrix.mul_sub, mul_one, n_sq, sub_self, mul_zero, neg_zero]

end AH
