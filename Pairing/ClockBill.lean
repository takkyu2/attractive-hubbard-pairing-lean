module

public import Pairing.ReferenceClock
public import Pairing.ScalarBill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quadratic density of one observation relative to the independent clock -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open Records

variable {J X I : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  (e : J ↪ X) (δ : I → X) (z w : Fock J) (a b l u : ℝ)

def base := 1 + 4*(l-1)*(u*a*Fintype.card J) - u*a*(odd z).card/2

def bill := (if z = w then base z a l u else 0) + 4*u*b*moves e δ z w

variable {a b u l}

theorem bill_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hx : u*a*Fintype.card J ≤ l-1) : 0 ≤ bill e δ z w a b l u := by
  apply add_nonneg _ (mul_nonneg (by positivity) (moves_nn ..))
  split
  · have he : (odd z).card ≤ Fintype.card J := card_le_univ _
    have hh := mul_le_mul_of_nonneg_left (show ((odd z).card:ℝ) ≤ Fintype.card J by exact_mod_cast he)
      (mul_nonneg hu ha)
    unfold base
    linarith only [hx,hh,hl',show 0 ≤ 4*(l-1)*(u*a*Fintype.card J) from
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hl)) (by positivity)]
  exact le_rfl

theorem sum_pins (b l : ℝ) (ha : 0 < a) (hu : 0 < u) :
    ∑ p : J × Bool, price e δ z z a b u l (some p) ^ 2 / tick z a u (some p) =
      l^2*(1+u*a*Fintype.card J)*(u*a*(even z).card) := by
  rw [Fintype.sum_prod_type]
  have he (j : J) :
      ∑ v : Bool, price e δ z z a b u l (some (j,v)) ^ 2 / tick z a u (some (j,v)) =
      if z.1 j = z.2 j then (l*(u*a))^2/(u*a/(1+u*a*Fintype.card J)) else 0 := by
    simp only [Fintype.sum_bool,price,tick,fee,accepts]
    rcases Bool.eq_false_or_eq_true (z.1 j) with ha'|ha' <;>
      rcases Bool.eq_false_or_eq_true (z.2 j) with hb|hb <;> simp [ha',hb]
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,pin_cost ha hu,even]
  ring

theorem bill_bound (b : ℝ) (ha : 0 < a) (hu : 0 < u) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hx : u*a*Fintype.card J ≤ l-1) :
    ∑ p, price e δ z w a b u l p ^ 2 / tick z a u p ≤ bill e δ z w a b l u ^ 2 := by
  rw [Fintype.sum_option]
  by_cases h : z = w
  · subst w
    have he : moves e δ z z = 0 := by simp [moves,allowed]
    rw [sum_pins e δ z b l ha hu,price,ite_eq_left rfl,idle,tick,
      bill,ite_eq_left rfl,he,mul_zero,add_zero,base]
    rw [show -u*(a*Fintype.card J) = -(u*a*Fintype.card J) by ring]
    apply stay_cost (by positivity) (by positivity) _ hl hl' hx
    rw [← split_card z,Nat.cast_add,mul_add]
  simp only [price,fee,h,false_and,ite_false,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_div,sum_const_zero,add_zero,bill,zero_add,tick,div_div_eq_mul_div,div_one]
  have he : l^2*(1+u*a*Fintype.card J) ≤ 16 :=
    (mul_le_mul (show l^2 ≤ 4 by nlinarith) (show 1+u*a*Fintype.card J ≤ 2 by linarith)
      (by positivity) (by norm_num)).trans (by norm_num)
  convert mul_le_mul_of_nonneg_right he (sq_nonneg (u*b*moves e δ z w)) using 1 <;> ring

end AH.Census
