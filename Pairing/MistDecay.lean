module

public import Pairing.MistSpots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An integrable distance penalty at the scale of the mean separation -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

variable {P D A B U : Finset (Site n)}

def boost (i r : ℕ) := (2:ℝ)^(4*(r/width i))
def damping (i r : ℕ) := (boost i r)⁻¹

theorem boost_pos (i r : ℕ) : 0 < boost i r := by unfold boost; positivity
theorem damp_pos (i r : ℕ) : 0 < damping i r := inv_pos.mpr (boost_pos ..)
theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity

theorem boost_sub (i : ℕ) (hr : r ≤ m) : boost i (m-r) ≤ boost i m * damping i r := by
  rw [damping,← div_eq_mul_inv,le_div_iff₀ (boost_pos ..),boost,boost,boost,← pow_add,← mul_add]
  apply pow_two_bound
  apply Nat.mul_le_mul_left
  exact Nat.div_add_div_le_add_div.trans_eq (by rw [Nat.sub_add_cancel hr])

theorem shell_bound (i l : ℕ) (x : Site n) :
    ((disk x ((l+1)*width i)).card:ℝ)*((2:ℝ)^(4*l))⁻¹ ≤
      18*(width i:ℝ)^2*tax 1 l := by
  have hw := width_pos i
  have he : 2*((l+1)*width i)+1 ≤ 3*width i*2^l := by
    have ht := Nat.lt_two_pow_self (n := l)
    nlinarith [Nat.mul_le_mul_left (width i) (show l+1 ≤ 2^l from ht),
      Nat.mul_le_mul_left (width i) (show 1 ≤ 2^l from Nat.succ_le_of_lt (by positivity))]
  have ha : ((disk x ((l+1)*width i)).card:ℝ) ≤ (3*width i*2^l:ℝ)^2 := by
    exact_mod_cast (disk_card x _).trans (Nat.pow_le_pow_left he 2)
  apply (mul_le_mul_of_nonneg_right ha (by positivity)).trans
  rw [tax,one_mul,← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),
    mul_pow,mul_pow,← pow_mul,mul_assoc,← pow_add,← add_assoc,pow_succ (2:ℝ) (l*2+l)]
  have ht := mul_le_mul_of_nonneg_left (pow_two_bound (by omega : l*2+l ≤ 4*l))
    (by positivity : 0 ≤ 18*(width i:ℝ)^2)
  linarith

end AH.Risk
