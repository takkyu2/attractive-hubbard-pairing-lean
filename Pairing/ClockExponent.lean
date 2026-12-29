module

public import Pairing.ClockBill
public import Pairing.JumpTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Row estimate on the exchange time scale -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census

def ratio (a b k d : ℝ) := 1024*d^2*k*b/a

def slack (a b : ℝ) := 1 + (b/a)^2

def expense (a b k d j : ℝ) := (4+32768*d^3*k^2) * j * (b^2/a)

theorem algebra {a b k d : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hd : 0 < d)
    (j q u : ℝ) (r : ℝ) (hr : r = ratio a b k d) :
    (1 + 4*(slack a b-1)*(u*a*j) - u*a*q/2) +
      4*u*(k*b)*(8*d*j*r + 64*d^2*q/r) =
    u * expense a b k d j - u*a*q/4 + 1 := by
  subst r
  unfold ratio slack expense
  field_simp
  ring

variable {J X I : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I] [Nonempty I]
  (e : J ↪ X) (δ : I → X) (z : Fock J) {a b u k r : ℝ}

theorem discounted (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hk : 0 < k)
    (he : r = ratio a b k (Fintype.card I)) (hr' : r ≤ 1) :
    ∑ w, bill e δ z w a (k*b) (slack a b) u * shieldWeight e δ w r ≤
    Real.exp (u * expense a b k (Fintype.card I) (Fintype.card J) - u*a*(odd z).card/4) *
      shieldWeight e δ z r := by
  have hd : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : 0 < r := by rw [he,ratio]; positivity
  have hz : 0 ≤ shieldWeight e δ z r := by unfold shieldWeight; positivity
  simp only [bill,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  simp only [mul_assoc (4*u*(k*b)),← Finset.mul_sum]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (jump_test e δ z hr hr')
    (show 0 ≤ 4*u*(k*b) by positivity)))
  rw [← mul_assoc (4*u*(k*b)),← add_mul,base,algebra ha hb hk hd _ _ _ _ he]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hz

end AH.Census
